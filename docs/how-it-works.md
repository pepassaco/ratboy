# How it works

## The pieces

```mermaid
flowchart LR
    Movie["Input movie<br/>(buttons and power)"] --> Console
    subgraph Console["Console"]
        CPU["CPU<br/>the processor"]
        PPU["PPU<br/>graphics chip"]
        APU["APU<br/>sound chip"]
        CART["Cartridge<br/>game and save memory"]
        BUS["Memory, timers, wiring"]
        CPU <--> BUS
        BUS <--> PPU
        BUS <--> APU
        BUS <--> CART
    end
    Console --> Out["Picture, sound levels,<br/>save file"]
    Console -. compared with .-> Ref["Reference emulator<br/>(Gambatte-Speedrun r717)"]
```

Each box is a separate part of the code, mirroring the chips of the real machine.

## One step at a time

The whole console is treated as a simple machine: take its current state and the buttons being
pressed, and produce the next state. One step is one *M-cycle*, the shortest time in which the
processor reads or writes memory (about a millionth of a second).

That has useful consequences:

- **Nothing is hidden.** The state is plain data that can be copied, saved and compared.
- **Nothing is random.** Real consoles differ at power-on and between revisions. In ratboy each such
  difference is a named setting.
- **Power is just another input.** Switching off and on happens at an exact moment, so a save
  interrupted halfway behaves the same way every time.

This shape is what a proof needs, and what a search for faster inputs needs too.

## How accuracy is checked

1. **Against a reference emulator.** ratboy and Gambatte-Speedrun r717 run the same input; at every
   frame, fingerprints of the registers, memory and picture are compared.
2. **Against hardware test ROMs.** Small programs that check individual behaviours of the real
   console. See [Project status](status.md).

## Where proofs come in

The plan, following [ratnes](https://github.com/mikolalysenko/ratnes) (a similar project for the NES),
is to write a precise mathematical description of the console, show that the emulator does exactly
what the description says, and then prove statements about the description, such as "no sequence of
inputs reaches this point in fewer frames". Today only a first part of that description exists, in
[Lean](lean.md), and it is checked against the processor tests, not proved equal to the emulator.

For the full technical design, see [Design](design.md).
