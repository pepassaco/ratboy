# SPDX-License-Identifier: GPL-2.0-only.
# Writes lean/RatboyModel/Machine/ChipNat.lean: every console specification commutes with a change
# of the chips' states (the display unit's and the sound unit's). Run from the repository root.
import re, io

MODS = ['GbClock', 'GbDmaMachine', 'GbBusMachine', 'GbCycle', 'GbBoot', 'GbPower']
# Handled by hand in the header of the generated file (recursion, or a shape the script does not do).
HAND = {'GbClock.ticks_n', 'GbClock.run_t', 'GbBusMachine.reads', 'GbCycle.cycle',
        'GbCycle.cycle_sent', 'GbCycle.settled', 'GbCycle.cycle_video', 'GbCycle.cycle_video_sent'}

def split_arrows(t):
    out, depth, cur = [], 0, ''
    i = 0
    while i < len(t):
        c = t[i]
        if c in '([{': depth += 1
        if c in ')]}': depth -= 1
        if c == '→' and depth == 0:
            out.append(cur.strip()); cur = ''
        else:
            cur += c
        i += 1
    out.append(cur.strip())
    return out

def defs(mod):
    s = io.open('lean/RatboyModel/Spec/%s.lean' % mod, encoding='utf-8').read()
    for m in re.finditer(r'^def (\S+) \{P A : Type\} : (.*)$', s, re.M):
        yield m.group(1), split_arrows(m.group(2))

def theorem(mod, name, ty):
    args, ret = ty[:-1], ty[-1]
    chips = ('GbCore P A', 'GbBusReads P A', 'GbApuOps A', 'GbPpuPort P', 'GbPpuCore P', 'P', 'A')
    if not any(x in chips for x in args + [ret]):
        return None
    binders, lhs, rhs = [], [], []
    dicts = {'GbApuOps A': ('oB', 'oA'), 'GbPpuPort P': ('xB', 'xA'), 'GbPpuCore P': ('cB', 'cA'),
             'GbBusReads P A': ('rB', 'rA')}
    for i, t in enumerate(args):
        x = 'x%d' % i
        if t == 'GbCore P A':
            binders.append('(%s : GbCore P A)' % x); lhs.append('(mapC f h %s)' % x); rhs.append(x)
        elif t in dicts:
            lhs.append(dicts[t][0]); rhs.append(dicts[t][1])
        elif t in ('A', 'P'):
            m = 'h' if t == 'A' else 'f'
            binders.append('(%s : %s)' % (x, t)); lhs.append('(%s %s)' % (m, x)); rhs.append(x)
        else:
            binders.append('(%s : %s)' % (x, t)); lhs.append(x); rhs.append(x)
    fn = '%s.%s' % (mod, name)
    l = ' '.join([fn] + lhs); r = ' '.join([fn] + rhs)
    if ret == 'GbCore P A':
        r = 'mapC f h (%s)' % r
    elif ret == 'A':
        r = 'h (%s)' % r
    elif ret == 'P':
        r = 'f (%s)' % r
    short = '%s_%s' % (mod, name.strip('\u00ab\u00bb'))
    return '@[simp] theorem %s %s :\n    %s = %s := by\n  chip_nat f h %s\n' % (
        short, ' '.join(binders), l, r, fn)

head = io.open('tools/lean/chipnat_head.lean', encoding='utf-8').read()
body, count = [], 0
hand = io.open('tools/lean/chipnat_hand.lean', encoding='utf-8').read()
chunks = dict()
for part in re.split(r'^-- @', hand, flags=re.M)[1:]:
    key, text = part.split('\n', 1)
    chunks[key.strip()] = text
for mod in MODS:
    src = io.open('lean/RatboyModel/Spec/%s.lean' % mod, encoding='utf-8').read()
    body.append('/-! ## `%s` -/\n' % mod)
    body.append('section\n' + '\n'.join(l for l in src.split('\n') if l.startswith('open ')) + '\n')
    if mod in ('GbBoot', 'GbPower'):
        body.append('open RatboyModel.Spec.GbBoot (GbBootChoice)\n')
    if mod == 'GbDmaMachine' or mod == 'GbBusMachine' or mod == 'GbCycle':
        body.append('variable [Reads f h rA rB]\n')
    for name, ty in defs(mod):
        key = '%s.%s' % (mod, name)
        if key in chunks:
            body.append(chunks[key]); continue
        if key in HAND:
            continue
        t = theorem(mod, name, ty)
        if t:
            body.append(t); count += 1
    body.append('end\n')
out = head + '\n'.join(body) + '\n' + chunks['end']
io.open('lean/RatboyModel/Machine/ChipNat.lean', 'w', encoding='utf-8', newline='\n').write(out)
print(count, 'theorems')
