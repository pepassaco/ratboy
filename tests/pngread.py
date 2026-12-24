"""A small PNG reader: read_png(path) -> (width, height, [(r, g, b)] row-major).

Non-interlaced grey, RGB, palette and their alpha forms; alpha is dropped.
"""
import struct
import zlib


def read_png(path):
    with open(path, "rb") as f:
        data = f.read()
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError("not a PNG: " + path)
    at, idat, palette = 8, b"", []
    while at < len(data):
        size, kind = struct.unpack(">I4s", data[at:at + 8])
        body = data[at + 8:at + 8 + size]
        at += 12 + size
        if kind == b"IHDR":
            width, height, depth, color, _, _, interlace = struct.unpack(">IIBBBBB", body)
        elif kind == b"PLTE":
            palette = [tuple(body[i:i + 3]) for i in range(0, len(body), 3)]
        elif kind == b"IDAT":
            idat += body
    if interlace or depth > 8:
        raise ValueError("unsupported PNG: " + path)
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[color]
    stride = (width * channels * depth + 7) // 8
    step = max(channels * depth // 8, 1)
    raw = zlib.decompress(idat)
    pixels, above = [], bytes(stride)
    for y in range(height):
        start = y * (stride + 1)
        kind, row = raw[start], bytearray(raw[start + 1:start + 1 + stride])
        for i in range(stride):
            a = row[i - step] if i >= step else 0
            b = above[i]
            c = above[i - step] if i >= step else 0
            if kind == 1:
                row[i] = (row[i] + a) & 255
            elif kind == 2:
                row[i] = (row[i] + b) & 255
            elif kind == 3:
                row[i] = (row[i] + (a + b) // 2) & 255
            elif kind == 4:
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                row[i] = (row[i] + (a if pa <= pb and pa <= pc else b if pb <= pc else c)) & 255
        above = bytes(row)
        if depth < 8:
            mask = (1 << depth) - 1
            values = [(row[x * depth // 8] >> (8 - depth - x * depth % 8)) & mask for x in range(width)]
            if color == 0:
                values = [v * 255 // mask for v in values]
        else:
            values = row
        for x in range(width):
            if color == 3:
                pixels.append(palette[values[x]])
            elif color in (0, 4):
                pixels.append((values[x * channels],) * 3)
            else:
                pixels.append(tuple(values[x * channels:x * channels + 3]))
    return width, height, pixels
