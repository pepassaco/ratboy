"""The assembler and ROM builder themselves; needs no executable."""
import unittest

from harness import AsmError, assemble, header_checksum, rom, SERIAL, MOONEYE_PASS


class Assembler(unittest.TestCase):
    def test_known_encodings(self):
        cases = {
            "nop": "00", "ld bc,$1234": "013412", "ld (bc),a": "02", "ld a,(hl+)": "2a",
            "ld (hl-),a": "32", "ld (hl),$5a": "365a", "ld b,(hl)": "46", "halt": "76",
            "add a,b": "80", "sub $10": "d610", "cp (hl)": "be", "add hl,sp": "39",
            "add sp,-2": "e8fe", "ld hl,sp+5": "f805", "ld sp,hl": "f9",
            "ld ($c000),sp": "0800c0", "ld ($c000),a": "ea00c0", "ld a,($c000)": "fa00c0",
            "ldh ($44),a": "e044", "ldh a,($44)": "f044", "ldh (c),a": "e2",
            "inc (hl)": "34", "dec sp": "3b", "push af": "f5", "pop hl": "e1",
            "jp hl": "e9", "jp nz,$150": "c25001", "call z,$200": "cc0002", "ret nc": "d0",
            "rst $38": "ff", "bit 7,a": "cb7f", "set 0,(hl)": "cbc6", "swap a": "cb37",
            "stop": "1000", "ld b,b": "40",
        }
        for text, want in cases.items():
            self.assertEqual(assemble(text)[0].hex(), want, text)

    def test_labels(self):
        code, labels = assemble("a: jr b\nnop\nb: jr a\njp b")
        self.assertEqual(code.hex(), "180100" + "18fb" + "c35301")
        self.assertEqual(labels, {"a": 0x150, "b": 0x153})
        assemble(SERIAL + MOONEYE_PASS)

    def test_errors(self):
        for text in ("ld (hl),(hl)", "frob", "jr $900", "ld a,nowhere"):
            with self.assertRaises((AsmError, ValueError), msg=text):
                assemble(text)

    def test_header(self):
        image = rom("nop", cart_type=0x13, rom_banks=64, ram_code=3, cgb=0x80)
        self.assertEqual(len(image), 1 << 20)
        self.assertEqual(image[0x147:0x14A], bytes([0x13, 5, 3]))
        self.assertEqual(image[0x14D], header_checksum(image))
        self.assertEqual((image[0x14E] << 8) | image[0x14F],
                         (sum(image) - image[0x14E] - image[0x14F]) & 0xFFFF)


if __name__ == "__main__":
    unittest.main()
