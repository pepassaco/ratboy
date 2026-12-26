# SPDX-License-Identifier: GPL-2.0-only.
# Writes lean/RatboyModel/Machine/RenderNat.lean from the generated ChipNat.lean: the same
# naturality theorems, with display operations that agree on everything but the render switch's
# reading (`PortAgrees` without `render`). Functions that read it (`rendered`, `switched`,
# `cycle_video`) are left out. Run from the repository root, after chipnat.py.
import re, io
src = io.open('lean/RatboyModel/Machine/ChipNat.lean', encoding='utf-8').read()
lines = src.split('\n')
out = []
i = 0
def skip_block(i):
    # skip until a blank line
    while i < len(lines) and lines[i].strip() != '':
        i += 1
    return i
while i < len(lines):
    l = lines[i]
    if l.startswith('/-- The console runs the PPU ahead'):
        i = skip_block(i); continue
    if l.startswith('/-- The state with its chips mapped'):
        i = skip_block(i); continue
    if l.startswith('/-- The operations agree through `h`'):
        i = skip_block(i); continue
    if l.startswith('/-- The display operations `GbPpuCore` agree'):
        i = skip_block(i); continue
    if l.startswith('/-- The same for the bus reads'):
        i = skip_block(i); continue
    if l.startswith('@[simp] theorem mapC_'):
        i += 1; continue
    if l == 'section' and i + 1 < len(lines) and lines[i+1] == 'open RatboyModel.Prelude' and 'mk_fold' in '\n'.join(lines[i:i+12]) and lines[i+2].startswith('open RatboyModel.Spec.State (Core)'):
        while lines[i] != 'end':
            i += 1
        i += 1; continue
    if l.startswith('  render : ∀ (a0 : P), xB.render'):
        i += 1; continue
    out.append(l); i += 1
s = '\n'.join(out)
# drop the theorems that read the switch
for name in ['GbCycle_rendered', 'GbCycle_switched']:
    s = re.sub(r'@\[simp\] theorem %s .*?\n\n' % name, '', s, flags=re.S)
s = re.sub(r'include hu in\n/-- `cycle` with the picture switch commutes too\. -/.*?\n\nend', 'end', s, flags=re.S)
s = s.replace('#print axioms cycle_video_nat\n', '')
s = s.replace(' PortAgrees.render (f := $p:ident),', '')
s = s.replace('macro "chip_nat "', 'macro "render_nat "')
s = re.sub(r'\bchip_nat f h\b', 'render_nat f h', s)
# shared names come from ChipNat
s = re.sub(r'(?<![\w.])(mapC_\w+|mapC|mk_fold|write_if_ahead_le|Agrees|CoreAgrees|Reads)\b', r'Nat.\1', s)
s = s.replace('Nat.Nat.', 'Nat.')
s = s.replace('namespace Ratboy.Machine.Link.Nat', 'namespace Ratboy.Machine.Link.RNat')
s = s.replace('end Ratboy.Machine.Link.Nat', 'end Ratboy.Machine.Link.RNat')
s = s.replace('instance reads_nat', 'instance reads_rnat')
head = '''/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Generated from ChipNat.lean by tools/lean/rendernat.py: `PortAgrees` without the render
-- switch's reading. Edit the generator, not this file.
import RatboyModel.Machine.ChipNat
/-! Every console specification that does not read the render switch (all but `rendered`,
`switched` and `cycle_video`) commutes with a change of the chips' states whose display operations
agree on everything but that reading. So such a function does not depend on how the switch is
read (`RenderIrr.lean`). -/
'''
body = s.split('\n')
# replace the original header (up to the namespace line)
k = next(j for j, x in enumerate(body) if x.startswith('namespace '))
s = head + '\n' + '\n'.join(body[k:])
s = re.sub(r'\n{3,}', '\n\n', s)
io.open('lean/RatboyModel/Machine/RenderNat.lean', 'w', encoding='utf-8', newline='\n').write(s)
print(s.count('theorem'), 'theorems')
