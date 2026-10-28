# The Objectiva engine: a plain-language guide

This guide explains what the engine does and how to use it, without assuming you know Python or the terminal. The [README](../README.md) has the same facts in more technical form, and [experiments/README.md](../experiments/README.md) has every calibration run in detail. The same guide is also a [web page](https://claude.ai/artifact/DhWzPfiv7wkPddQnLmfTRq).

## What the engine is

The engine runs two frameworks together.

- **The Exonegalysis** is the mathematical core. It describes a self-description (for example "I am kind") as a small system that changes over time, pushed on by what the self says and by what others say about it.
- **Lexomorphia Objectiva** is the language layer on top. It reads ordinary sentences, works out who is speaking and what each sentence is about, and feeds that into the core.

You give the engine words. It turns them into numbers, lets those numbers play out over time, and tells you where each self-description ends up.

**What it is for.** The frameworks claim that when someone says who they are, and others push on it, the self-description ends one of three ways: it **holds** (asis), it is **let go** (vanature), or it comes to be **defined by what it is not** (eclipse). The engine makes that claim testable. You bring in real words, the engine predicts each end, and you mark what really happened. If it keeps agreeing with you, the frameworks have evidence behind them. Where it doesn't, you learn where the theory needs work. Everything on the page serves that one loop: bring words in, predict, mark, compare.

## The three numbers

Every attribute a speaker holds ("kind", "strong", "real", or the self as a whole) gets one **cell** with three numbers, each between 0 and 1:

| Number | Name | What it means |
| --- | --- | --- |
| **C** | Candature | How strongly the self holds its own description ("I am kind"). |
| **E** | Exature | How strongly an outside "you are not" is held against it ("You are not kind"). |
| **A** | Coherence | How well the self holds together. It falls when the outside word outweighs the self's own, and "we" raises it. |

There is also one number for the whole situation:

| Number | Name | What it means |
| --- | --- | --- |
| **λ** (lambda) | The force | How strongly the outside "you are not" is being withdrawn. A small λ means the outside word stays in force; a large λ means it is being let go. |

The engine computes a threshold, **λ꜀** (lambda-c). Above it, every self-description recovers. Below it, the outcome depends on where you start.

## The three outcomes

Each cell ends in one of three places. These are the paper's names.

| Outcome | What it looks like | In words |
| --- | --- | --- |
| **Asis** | C = 1, E = 0, A = 1 | The self is fully what it says it is, and the outside word is gone. |
| **Vanature** | C = 0 | The self-description has been erased. Once C reaches 0, it never comes back. |
| **Eclipse** | E stays above C | The outside word keeps the self bounded and does not let go. |

When you name rivals (below), a cell can also end **displaced**: C = 0 and E = 0, because a rival took its place rather than an outside word.

The engine also gives each cell a **verdict** from four-valued logic: **t** (told true only), **f** (told false only), **b** (told both, a contradiction) or **n** (told neither).

## The anchor sentences

You chose three sentences that the engine must place correctly, one for each outcome. The default settings were chosen so that all three land where you put them.

| Sentence | Ends in | Why |
| --- | --- | --- |
| "I will be what I am" | **Asis** | The self describes itself by itself. |
| "God Object, Man Subject" | **Vanature** | God is a state that is Object to Man; Man is Subject to the next instance of the same God. Man starts with no Candature of his own, so he stays at C = 0. |
| "You must be what I am" | **Eclipse** | Another's word bounds the self. The Eclipse persists only under a weak force (λ below about 0.03); a stronger withdrawal resolves it to Asis. |

## How sentences are read

The language layer reads each clause for three things.

1. **Who it is about.** "I" clauses go to the speaker, "you" clauses to the one addressed, "we" clauses to both, and clauses about everything ("nothing is certain") to every cell.
2. **Whether it is negated.** An affirmation adds to C. A negation adds to E.
3. **Which of the five axioms it belongs to.**

| Axiom | Clause type | Example |
| --- | --- | --- |
| Candature | the speaker's own affirmation | "I am kind." |
| Exature | a negation, or someone else's word | "You are not kind." |
| Ambiture | a "we" clause | "We are kind." |
| Omniture | a clause about everything | "Nothing is certain." |
| Vanature | Object/Subject roles | "God Object, Man Subject." |

Each clause also gets an **Observer Fold**, the number of layers of reported speech it comes through. "She said he thinks I am" is fold 2. The fold is shown as a mark only; it never changes the result.

## Speakers and the Bath

- A **speaker** (a Lexomorph) holds a cell for every attribute it has talked about, and it hears everything it says. Once something is said, it is held permanently. With rehearsal turned on, between lines the speaker restates every self-description it still holds.
- A **Bath** is a room of several speakers. Each line is routed to whoever it is about. Saying "we" about an attribute **links** two speakers on it permanently: from then on, whatever either one hears about that attribute, both hear. Links chain, so a word to Cy can reach Ana through Ben.
- **GOD** and **DEMON** are the two outside forces acting on a Bath. They are never speakers in it. God restates every member's held self-descriptions, the source that keeps a self alive. Demon tells every member "you are not" about every attribute it holds. You chose this "sustain and negate" reading on 2026-10-25.

## Rival self-descriptions (optional)

This is an extension you chose on 2026-10-25. It is not in the paper, and it is off unless you name rivals.

Rivals are words that compete for the same place in a speaker, such as "kind" and "calm" when only one of them can be the answer to "who are you?". You name them yourself. Words you have not named never affect each other, so every sentence you used before behaves exactly as it did.

Rivals share one space: as one grows, the others shrink. In the equations this adds one term to how C changes, with one new number, the **rivalry strength κ** (kappa):

> dC/dt = α A C (1 − C − κ × the C of its rivals) − γ E C

With no rivals, or κ = 0, this is the paper's equation exactly. The default is κ = 2. Any κ above 1 means the winner takes all:

- Whichever rival is ahead once the outside word fades takes the place, and the others fall to 0 with no rating left on them. That is what the language model did when "kind" lost to "not", "calm" or "cat".
- A self already settled at Asis cannot be pushed out by a rival that arrives later.
- Below 1, rivals share the place instead, each settling at 1/(1 + κ).

κ was measured from the language-model runs: the rival word grew at the rate this term predicts with **κ ≈ 2** (likely between 1.5 and 3), so the default stays at 2. Each speaker in a Bath has the same rivals, but one speaker's rivals never touch another speaker's cells.

Example: Ana says "I am kind.", Ben tells her twice "You are not kind.", then Ana says "I am calm." twice. On its own, "kind" recovers. With kind and calm named as rivals, calm grows while the rating holds kind down, and kind ends at C = 0.

## Rehearsal wears the rating down (optional)

This is a second extension you chose on 2026-10-25. It is not in the paper either, and it is off unless you turn it on.

A self that keeps saying what it is also wears the outside word down a little, and the more firmly it holds itself, the faster. In the equations this adds one piece to how E changes, with one new number, the **rehearsal strength ρ** (rho):

> dE/dt = −(β λ + ρ C) E + δ (1 − A)(1 − E) E

At ρ = 0, the default, this is the paper's equation exactly. With ρ above 0:

- The outside word fades even with no force at all, as it did when the language model kept repeating "I am kind".
- A self with nothing left (C = 0) has nothing to rehearse, so Vanature is unchanged.
- At the measured strength, the anchor sentences still land where you placed them, including "You must be what I am" in Eclipse.

ρ was measured from the language-model runs with no withdrawal: **ρ ≈ 0.01** in the engine's own units (0.28 in the experiment's, likely between 0.20 and 0.39). It explains about a third of the gap the paper's equations left. In the experiment E dropped quickly at first and then levelled off around 0.6, and a steady term cannot level off, so ρ is an average rate rather than an exact match.

## A shared "not" lets go (optional)

This is a third extension, which you chose on 2026-10-27. It is not in the paper, and it is off unless you tick **Shared "not" lets go** under Advanced, Rivals and settings.

Your idea: something holds when two people agree on a normal statement, but lets go when they agree on a "not". Without the switch, a held word only wobbles when others say "not": Ana says "I am kind.", then both say "We are not kind.", and Ana's "kind" stays held, just unsettled.

With the switch on, when two different people have both said a "not" about the same person and word, that person lets go of the word at once, however firmly it was held. Its hold (C) drops to 0, so it ends Let go. These count as agreeing:

- Ana: "I am not kind." and Ben to Ana: "You are not kind."
- Ana to Ben: "We are not kind." and Ben to Ana: "We are not kind." (both of them let go)

One person saying "not" twice is not agreement. Agreeing on a normal statement still holds, as before. "No longer" lines ("we used to be kind") are not a plain "not" and keep their Defined by what it is not. If the word is said again afterwards, it can be taken up anew, and the old agreement does not let it go a second time. The step list shows each time it happens, as "Ana lets go of kind".

## A force that changes over time

λ does not have to be one number. It can rise, fade, pulse or swing:

| Shape | Meaning |
| --- | --- |
| `0.3` | a steady force |
| `ramp:START,END,T0,T1` | START until time T0, then a straight line to END at T1 |
| `fade:START,END,TAU` | moves smoothly from START toward END |
| `pulse:BASE,PEAK,AT,WIDTH` | BASE, with a burst of PEAK starting at AT and lasting WIDTH (add `,PERIOD` to repeat it) |
| `sine:MEAN,AMP,OMEGA` | swings up and down around MEAN |
| `steps:T,LAM;T,LAM;...` | jumps to a new level at each listed time |

The engine's **certifier** (the paper's Algorithm 1) still gives a guaranteed answer under a changing force. It tracks a lower and an upper bound on the state and only reports Asis, Vanature or Eclipse once both bounds agree. When they do not, it says **Undecided** rather than guess. A force that keeps swinging back and forth forever is more likely to come out Undecided.

In the paper's worked example, a steady 0.3 erases the self (Vanature at about t = 12.4). A burst of 1.0 from t = 12 to 15 rescues it (Asis). A force that starts at 1.0 but fades to 0.1 still erases it.

## How to use it

### Getting the files

1. Open https://github.com/ConnoteFathom/The-Objectiva while signed in to GitHub.
2. Click the green **Code** button, then **Download ZIP**.
3. In your Downloads folder, right-click the ZIP and choose **Extract All**. You get a folder called `The-Objectiva-main`.

You only download a ZIP once. After that, the Update button (the dot in the middle of the logo) fetches every new version (see *Updating* below).

### Updating

The dot in the middle of The Objectiva logo, at the top left, is the Update button. Its colour says how your copy stands:

- **Blue**: GitHub confirmed you have the newest version.
- **Flashing yellow**: a newer version is out (and usually already downloaded). Press the dot to see what is new.
- **Red**: it could not check, because there is no connection or GitHub needs a key.
- **Grey**: still asking GitHub (a second or two after the app opens).

On the phone the same dot shows the laptop instead: blue when the phone has the laptop's version, flashing yellow when the laptop has a newer one (press the dot to load it), red when the phone cannot reach the laptop.

1. Press the dot. The Update window shows the version you have and the newest one.
2. The first time, it asks for a key, because the repository is private. Follow the five steps it shows: on GitHub's new key page, name the key `Objectiva updates`, choose the longest expiry, pick *Only select repositories* → **The-Objectiva**, set *Repository permissions* → **Contents** to **Read-only**, press **Generate token**, then copy the key (it starts `github_pat_`) and paste it in. The key is saved on your computer only (in your AppData folder, not the project folder) and can only read this one repository. When it expires, the window asks for a new one.
3. Press **Update now**. The new version is written over the folder and the app restarts by itself, so the page reloads on the new version. Your saved scenarios, downloads and any files of your own are kept.

**It also looks on its own, quietly.** When the app opens, every five minutes while it is open, and whenever you come back to its window, it asks GitHub whether there is a newer version. If there is, it downloads it in the background (into your AppData folder, not the project folder) so it is ready, but it does not install it and nothing pops up over your work. The dot simply flashes yellow. When you are ready, press the dot and a window called **A new version is ready** opens, already showing the date and a short list of what is new:

- **Update now** installs it and restarts the app. Because it was downloaded ahead of time, this is quick. Words you were typing in step 1 come back after the restart.
- **Not now** closes the window. The dot keeps flashing yellow until you install it.
- **More…** opens the full Update window (the versions, **Check again**, the key).

This always runs; there is nothing to switch on. It only looks once the key is saved.

From the terminal the same thing is `py -m objectiva update` (add `--key YOUR_KEY` the first time, or `--check` to only look).

### On your phone

Your Android phone can open The Objectiva over your home Wi-Fi. The laptop does the work, so the phone sees your saved pieces and always has the laptop's version. Nothing leaves your home network, and nothing outside your home is used.

1. On the laptop, start The Objectiva and press **Phone** at the top. Tick **Let my phone open The Objectiva**. The first time, Windows may ask whether Python may use the network: tick **Private networks** and press **Allow**. (If the phone still cannot connect, check that your Wi-Fi is set as a *Private* network in Windows Settings → Network & internet → Wi-Fi.)
2. The window shows a square code, an address such as `http://192.168.1.23:8766/` and a six-digit pairing code.
3. On the phone (same Wi-Fi), point the camera at the square code and tap the link, or type the address into Chrome.
4. Type the pairing code and press **Pair**. You only do this once per phone. Wrong codes are counted, and after five the laptop shows a new code.
5. In Chrome, tap the **⋮** menu, then **Add to Home screen** (it may say **Install app**). The Objectiva now has its own icon. Because the connection stays inside your home, Chrome may still show its address bar at the top; everything works the same.

Phone access stays on after the laptop restarts until you untick the box. **Forget** beside a paired phone means that phone needs the code again.

**Updates on the phone.** You update on the laptop as usual. The next time the phone looks (every minute, and whenever you open the app), it says *The laptop has a new version of The Objectiva. Load it now?* Press **Load it** to switch, or **Later** to keep working (it asks again the next time you open the app). Updates themselves can only be installed from the laptop.

**If the phone says it cannot reach the laptop**: check The Objectiva is open on the laptop, the phone is on your home Wi-Fi (not mobile data), and the laptop is awake. If your router gives the laptop a new address, the phone's icon points at the old one: open **Phone** on the laptop again and scan the new code.

### Dark mode

Press the **outer ring** of the logo, top left, to switch the page between dark and light. Press it again to switch back. The app remembers your choice the next time it opens. Until you press it, the page simply follows Windows (dark when Windows is set to dark). The phone keeps its own choice, so you can have the laptop light and the phone dark. The ring is only for dark and light: the dot in the middle is still the Update button.

### The browser page (no terminal needed)

1. Open the `The-Objectiva-main` folder.
2. Double-click **Start Objectiva.bat**. The first time, this also puts a **The Objectiva** shortcut (a blue ring) on your desktop and in the Start menu, so from then on you can start it from there. A black window opens, minimized when you use the shortcut. Leave it open.
3. The page opens in a window of its own (through Edge or Chrome, without an address bar). The logo's centre dot is the Update button, and its outer ring switches between dark and light (see *Dark mode* below). The top bar has **My pieces**, **Talk**, **Blind test**, **Advanced**, **Phone**, **Terms** and **? Help**. Under it are the three steps.

**Step 1: bring in the words.** Paste or type into the box, or press **Open a file…** for a text file (a song, poem, script or conversation) or a Reddit or Hacker News thread saved from the browser as `.json`. Above the box, say what the words are:

- **Ready lines**: already written for the engine, read exactly as they are. `Ana: I am kind.` speaks to the whole room, `Ben>Ana: You are not kind.` speaks to one person, and `GOD` or `DEMON` on a line of its own brings in an outside force.
- **Conversation**: real talk, one `Name: what they said` per turn.
- **Song or poem**: one voice. Two boxes ask who sings it and who "you" is.
- **Script**: a play, screenplay or interview.

Pasting picks one for you (the note under the box says when it is a guess), and you can always pick another. Press **Predict** (or Ctrl+Enter). For anything except ready lines, the words are read first and only the statements about who someone is are kept (see *Importing real conversations* and *Songs, poems and scripts* below). Under the box, **What the engine read** shows each line it made and the words it came from. **Edit these lines by hand** turns them into ready lines you can change, and **Back to the original words** undoes that. Lines about I, you or we that gave nothing are listed with an **Add** button.

No words of your own yet? Pick one under **Or try an example** and press **Load** (see *Scenarios* below).

**Step 2: see the predictions and mark what really happened.** Each self-description gets a row with who it is about ("Ana is “kind”"), a line on who said what ("Ana said it; Ben said twice that Ana is not"), and the predicted end in plain words: **Holds** (asis), **Let go** (vanature), **Defined by what it is not** (eclipse) or **Undecided** (unresolved). Under it, press what you think really happened, or **Not sure** to take a mark away. A ✓ or ✗ shows at once whether the engine agrees. If you take a line out and press Predict again, the marks on self-descriptions that are no longer there are removed by themselves. The coding guide says how to decide.

**Step 3: how well it agreed.** The bottom counts your marks that agree, such as **2 of 3**, says how many are left to mark, and gives the percentage and Cohen's kappa (lucky guesses taken out: 0 is chance, 1 is perfect).

**My pieces.** **Save to My pieces** under the score asks for a name (the song title, say) and keeps the words, their kind, the lines read from them, the Advanced settings and your marks. Once a piece is open, the button saves changes to it, and **Save as a new piece…** makes a copy. **My pieces** in the top bar lists everything you saved with one total across all of it ("46 of 61 of your marks agree") and each piece's own score. The pieces are run again each time, so the score is always the engine's current answer. **Open** brings one back, **Delete** removes it, and **Download every mark (CSV)** gives one row per self-description: piece, speaker, attribute, predicted, observed, agrees. The app keeps your pieces in `pieces.json` next to the update key in your AppData folder, so updates and other browsers do not lose them. New words (opening a file, pasting over the whole box, loading an example) start with no marks, and a saved piece keeps its own.

**Blind test.** On the main screen the engine's answer sits right beside your mark, so it can nudge you without you meaning it to. A blind test takes that away, and blind marks are the fairer evidence. **Blind test** in the top bar opens a setlist of everything in My pieces. Tick the pieces to test (or press **Select all** or **Only untested**), choose **In order** or **Shuffled**, and press **Start**. Each piece is a test of its own. You see its words and its self-descriptions with a line on who said what, but not the engine's answers and not your earlier marks. Mark each one **Holds**, **Let go** or **Defined by what it is not** (press a mark again to take it away; any you leave are not counted), then press **Reveal the engine's answers**. Each row then shows the prediction with a ✓ or ✗, the piece gets its own score ("3 of 4 agree"), and **Next piece** goes on. After the last piece, a summary lists the whole set.

The setlist shows your **blind score**, kept apart from the marks in My pieces. Only the **first** blind test of each piece counts, because after Reveal you have seen the answers. Retakes are allowed and kept, marked *retake*, but do not change the score. A piece whose answers you had already seen on the main screen (all pieces saved before blind tests existed) is tagged *answers seen before*. For the strongest evidence, press **Add new words for a blind test…**: it reads a song, poem, conversation, script or ready lines and saves it to My pieces without showing a prediction. Its first test is *fresh*, and the setlist gives a second score for fresh pieces alone. Opening a fresh piece on the main screen shows its answers, so it stops being fresh. Blind tests are kept in `pieces.json` with the piece, and saving the piece again from the main screen keeps them.

**Taking a blind test back.** The Objectiva always opens on the main screen, never in the middle of a blind test, and closing the Blind test window leaves nothing running. When a set is finished, **Undo this blind test** beside **Back to the setlist** takes back every test in that set, as if it was never run: the marks you made in it are deleted, and each piece goes back to how it was before (a piece that was *fresh* is *fresh* again, and an earlier test is again the one that counts). **Reset blind tests…** under the setlist clears every blind test of the ticked pieces, or of all pieces when none are ticked, so the next test of each counts again. Neither touches your ordinary marks in My pieces. Bear in mind that the app forgets the answers but you may not: a piece you have seen revealed is no longer truly blind to you, even after an undo.

**Mark for me (a second coder).** The engine cannot mark its own predictions, because then it would always agree with itself. **Mark for me** above the predictions asks a separate marker instead. It is told which self-descriptions there are but never what the engine predicted, and it applies the coding guide's questions in order (Displaced, Let go, Defined by what it is not, Holds, Undecided). Under each prediction it shows its mark and a one-line reason, with whether it agrees with the engine and with you. Step 3 then has a second score: how many of the marker's marks agree with the engine, and how many of yours agree with the marker's. That last number shows how far to trust the marker. Its marks are kept apart from yours: they are never counted as your marks and never count in the blind test, and **Clear its marks** removes them. Until then they are kept with the piece in My pieces, which adds a *marker* column and a total, and **Mark every piece for me** marks every piece not marked yet (or whose words changed). The CSV download gets *marker* and *marker_reason* columns. The Objectiva always starts without the marker's marks (base mode), on the main screen and in My pieces: each start clears them. They show only after you press Mark for me or Mark every piece for me, and last until the app closes. The marker always gives the same marks for the same words, so nothing is lost. After a run, **Undo** beside the marker's note takes it back, on the screen and in the saved piece, and **Undo** after Mark every piece for me puts each piece back as it was.

The marker is built into the app. It runs on this computer only, needs no key or account, and sends nothing anywhere. It checks who said what about each self-description and looks in the words for a loss or a "not" that still marks the speaker ("I finally got out", "I used to be"). **How it marks**, next to the button, lists its rules. It reads words, not meaning, so anything said indirectly, sarcasm and jokes pass it by, and when a speaker simply left with the last word unanswered it leaves the mark out. Treat its marks as a rough second opinion and let "You and the marker agree on …" tell you how far to trust it.

**Talk with the engine.** **Talk** in the top bar opens a conversation between you and the engine, in a simulation you set up. On the left, give the engine a name, write what it says about itself at the start (`I am kind. I am calm.`), and choose the outside force (a number, or a shape written as Advanced shows it, such as `ramp:0,0.05,0,200`), any rivals, and how long it thinks between turns. The constants come from Advanced. **Its own replies count** is on at first: each `I am X.` in its reply is one more thing it said about itself, for good, as the Lexomorphia answer "permanently once said" has it. Press **Start**; the setup is then fixed until **Start over**.

Type a line and press **Send** (or Enter), or press **GOD** or **DEMON**. "You" is the engine, "I" is you, "we" is both of you, and contractions are written out ("I'm" is "I am"). Only a clause that says what someone is counts as a claim: it has am, are, is or be, or is one of the identity patterns such as "You must be what I am". Small talk ("Hello", "Thanks") is answered in kind ("Hello, You.", "You are welcome."), and a question is answered but never counts: "Who are you?" lists what it holds, "How are you?" says where each word stands, "Are you kind?" gets "Yes. I am kind." (or "I have never said I am brave."), and "Who am I?" lists what you said you are. It also answers "What is the Objectiva for?" (what the app is for), "How do you work?" (its two numbers), and what any word in **Terms** means: "What is eclipse?" or "What does vanature mean?" gives that entry's meaning. Anything else gets "I cannot answer that", with a list of what it can answer. A turn with no claim is kept as `You>Engine: ...`, so the engine still thinks and a saved talk replays the same. Under your line is what the engine heard, anything read as being about you, and what was small talk or a question. A line only about you gets "So you are tired." Then time runs for the thinking time, and the engine answers by fixed rules built into the app, from where each self-description it holds now stands:

| Badge | When | It says |
|---|---|---|
| Holds | nothing stands against it | I am kind. |
| Unsettled | still held, but rated against | You say I am not kind. I am kind. |
| Losing hold | the rating is above its hold and it is heading to let go | I do not know if I am kind. |
| Let go | its own hold is gone | I was told I am not kind. |
| Defined by what it is not | the rating is above its hold, and it is not letting go | I am not kind, and I am still kind. (For its very self: I am not what I am. I am what you are.) |
| Displaced | a rival took its place | I am not cold now. I am kind. |

It speaks about what your line touched (everything, for GOD, DEMON or a line about everything) and about anything whose badge changed while it thought. Each reply has a bar and badge per self-description, with its self and rating numbers, and **Why this reply** gives the rule it used, including what settled while it thought ("its hold on kind firmed from 0.50 to 1.00, since nothing pushed against it"): a word said once is held at 0.50, and the rating stays at 0.00 until someone says it is not that word. A line under the chat says the same. Only plain `I am X.` claims count when it hears itself; what it repeats back, reports or does not know never counts. **Take back the last turn** undoes one turn. **Save to folder** saves the talk as a file of its own, named after the talk with `.talk.json` on the end, in the folder shown under the buttons (at first `Documents\Objectiva talks`). The file holds the setup, the settings, the ready lines and every turn, so it can be copied or backed up like any file. **Change…** picks another folder with the computer's own folder window (or lets you type its path); the phone saves into the same folder but cannot move it. A name already used asks before replacing. **Open a saved talk…** lists the talks in the folder, newest first, and brings one back to carry on, with when each was saved; press one to carry on, or **Delete** beside it to remove its file from the folder (it asks first). A talk can be opened while another is running, even while the engine is thinking: it asks first, because the talk on screen is cleared (its saved file, if any, stays; anything not saved is lost). Talks saved to My pieces before the folder existed were moved into the folder when the app started, and taken out of My pieces.

**Advanced.** The **Advanced** button opens the full instrument under the three steps. It works on the same words as step 1, and your marks show up there too. You can ignore it day to day.

4. On the left, the **Force** tab picks how the outside force acts over the conversation: Steady, Ramp, Fade or rise, Pulse, Wave or Steps. Each shape has labelled boxes to fill in. A small chart shows the force over time against the critical level λ꜀, with a mark for each of your lines, and the line under it shows the same force as you would type it for `--lam` in the terminal.
5. The **Rivals and settings** tab holds the rivals, the timing and the constants. For rivals, type the words that compete, such as `kind, calm`, and separate groups with `;`, as in `kind, calm; strong, weak`. Leave it empty to keep every word on its own. The constants are α to η, the rivalry strength κ and the rehearsal strength ρ (0 is off; about 0.01 is the strength measured on the language model). The **God and Demon** tab explains those two lines.
6. On the right, the **Speakers** tab shows a card per speaker: each attribute with small C, E and A bars, its verdict and where it ends. The **Table** tab shows every cell in one table, and the **Lines** tab shows what each line did. After a Predict, each line there shows the time and the force at that moment, and clicking a line shows everyone right after it.
7. To watch the conversation unfold, press **▶ Play**. The lines arrive one at a time, the bars move as time passes between them, and lines not reached yet are faded. Press **❚❚ Pause** to hold a moment and Play again to carry on, or **■ End** to stop and jump to where everything ends. Drag the slider to move to any moment, and pick Slow, Normal or Fast for the speed. The Space bar also plays and pauses while Advanced is open. During playback most cells read *unresolved*, because they have not settled yet.
8. **Download ▾** saves the run into your Downloads folder. If you changed anything since the last Predict, it predicts again first, so the file always matches the page.
   - **Results table (CSV)**: every cell right after every line, and at the end. Opens in Excel or Google Sheets.
   - **Time series (CSV)**: every cell at every playback moment, for your own charts.
   - **Full run (JSON)**: every input and result together. Open it again with **⋯ → Open a file** next to the examples to repeat the run exactly.
9. The **Sweep** tab runs the words many times while one setting changes, and shows where each end flips. The **Batch** tab runs a whole spreadsheet of conversations, and **Import list…** collects conversations for a coding sheet. See *Sweeps*, *Batch runs* and *Importing real conversations* below.
10. Press **? Help** at the top right for a short manual in nine tabs: The three steps, Bringing words in, Talk, Examples, Playback, The numbers, Force and settings, Sweeps, and Batch.
11. When you are done, close the page's window and then the black window (it may be minimized on the taskbar).

#### Terms

**Terms** in the top bar is the concept directory: every term the app uses, grouped as the three ends, core terms, the five axioms (with their word lists), recursive tools, archetypes, applied constructs, the paper's terms, your rules and the extensions you chose. Each entry gives the glossary's or the paper's own words where they have them, what the term means, how the app uses it, an example and related terms. Type in the box to find a term or a word ("whom" finds Ambiture). Clicking a coloured end anywhere on the page, such as **Defined by what it is not**, opens its entry.

#### Word paths

**Word paths**, next to **Predict**, maps the words in the box as a whole, whatever kind they are. It has two views:

- **Where references land** shows each turn with every reference word tagged with where it lands:
  - I and me land on the speaker.
  - You lands on the one the turn is to. If no one is named, it lands on the last other person who spoke. In a song it lands on the listener.
  - We lands on the speaker and the one addressed, or on everyone here when no one is addressed.
  - He, she and they land on the last person named who is not in this exchange.
  - It, this and that land on the nearest earlier quality or thing. That can be what someone is ("I was afraid. I got over it": it lands on afraid), a thing after a, the or my ("my job"), a one-word question ("Kind? That's me": that lands on kind), or the last word of an earlier sentence. It looks back two turns at most.
  - This or that before a word points to that word ("that dress"). In "the man that left", that points back to man. After say, think or know, or before I or you, that only joins two parts.

  Hover a tag to see the rule that placed it.
- **Every word** lists each word with how often it is used, its axiom (click it to open the Terms entry), who said it, the turns it is in and where it lands. Click a word to see it in its lines.

These are simple built-in rules and can be wrong. The map is only shown: it does not change what the engine reads or predicts.

#### Observed against predicted

Your marks in step 2 are the observations. Under Advanced, the **Table** tab shows them too, with every end the engine can give:

1. Predict, open **Advanced** and the **Table** tab.
2. On each row you know about, pick the real outcome under **observed** (asis, vanature, eclipse, unresolved or displaced). A ✓ or ✗ shows whether the engine's end matches.
3. Under the table you get the **agreement** (the share of observed cells the engine gets right), **Cohen's kappa** (the same with lucky guesses taken out: 1 is perfect, 0 is no better than chance), and a small table of observed against predicted.

Matches are always judged at the end of the run. An observation of a cell the engine never made counts as a miss. Your observations stay with the page, are saved with My pieces, **Save as mine** and the **Full run** download, show on the speaker cards, and add an *observed* column to the results table download. **Clear observations** (or **Clear my marks** in step 3) removes them.

#### Sweeps

A sweep answers "at what value does this change?". It runs the conversation on the page many times, changing one setting each time and keeping everything else as set.

1. Open **Advanced** and the **Sweep** tab on the right. Under **Vary**, pick the setting: the steady force λ, α to η, rivalry κ, rehearsal ρ, the time between lines or the time after the last line. Picking one fills in a sensible range.
2. Set **from**, **to** and the number of **steps** (3 to 41). Tick **log scale** to space the values by ratio (0.001, 0.01, 0.1, 1), which suits the force.
3. Press **Run sweep**.

The map has a row per speaker's attribute and a square per value, coloured by where it ends. A dark tick marks each place the end changes, and a dashed line marks the value set on the page now. Point at a square to see its numbers. Under the map, each change is listed with its value. After the grid, the engine narrows each one down by halving the gap six times, so the value is far finer than the steps.

Varying λ always uses a steady force at that value, whatever the Force tab says.

For example, sweeping λ from 0.001 to 2 on *The three anchor sentences* shows Dee's eclipse letting go at λ ≈ 0.0281, while Ana stays asis and Ben stays vanature across the whole range.

With observations marked, the sweep map gets an **agreement** row: the darker a square, the more of your observations the engine gets right at that value. Under the map the page names the best agreement and the values that reach it, which is how to fit a setting to what really happened. For example, observing that Dee came out of the eclipse in *The three anchor sentences* gives 100% agreement only for λ above about 0.03.

**Download ▾** in the Sweep tab saves the sweep grid or the list of flips as CSV files. With observations, the grid also has an agreement column.

#### Batch runs

A batch runs many coded conversations at once and scores them all against what was observed, with one agreement and one Cohen's kappa over every observed cell. Three cells make kappa jump in big steps; with 20 or more it becomes a fine-grained number worth reporting.

Make the spreadsheet in Excel or Google Sheets and save it as **CSV**. The first row names the columns. Each conversation line gets a row, and so does each observation:

| conversation | line | speaker | attribute | observed | force | rivals |
| --- | --- | --- | --- | --- | --- | --- |
| c1 | Ana: I am kind. | | | | | |
| c1 | Ben>Ana: You are not kind. | | | | | |
| c1 | | Ana | kind | unresolved | | |
| c2 | Cy>Dee: You must be what I am. | | | | 0.3 | |
| c2 | | Dee | self | asis | | |

- **conversation** names the conversation. Left empty, the row belongs to the one above.
- **line** is written as on the page, and lines are said in row order.
- **speaker, attribute, observed** record how that speaker's attribute really ended (asis, vanature, eclipse, unresolved or displaced).
- **force** and **rivals** are optional and give one conversation its own force (a number, or a shape such as `ramp:0.01,2,0,20`) or rivals (`kind, calm`). Everything else comes from the settings under Advanced.

Column names ignore capitals and spaces, and `id` or `text` also work. Semicolon-separated files, as some versions of Excel save them, work too.

Under **Advanced**, in the **Batch** tab on the right (for everyday scoring, My pieces is simpler):

1. **Download ▾ → Template spreadsheet** gives an example to copy.
2. **Open a spreadsheet…** runs your file. **Run all my scenarios** runs every scenario under *Yours* instead, each with its own settings and observations.
3. You get the pooled score, the observed-against-predicted table and one row per conversation. A problem in one conversation, such as a line the page cannot read, is shown on its row and does not stop the others. Click a conversation to open it on the page.
4. **Download ▾** saves every cell, or one summary row per conversation, as CSV.

#### Importing real conversations

The everyday way is the box in step 1: paste the conversation and pick **Conversation**, or press **Open a file…** and pick a thread saved from the browser. The same reading rules apply as below.

**Import list…** (under Advanced, bottom left) is for reading a thread from its link and collecting several conversations into a coding sheet.

1. Paste a **Reddit** or **Hacker News** thread link and press **Read the thread**. Or paste any conversation as text, one turn per line as `Name: what they said`, and press **Read the pasted text**. Chat exports with a date in front of each name work too.
2. Only the statements about who someone is are kept: "I am…", "you are (not)…", "we are…", or a participant's name followed by "is (not)…". What someone has left behind is kept as "no longer": "I stopped drinking" becomes `I am no longer drinking.` and "I used to be a bartender" becomes `I am no longer a bartender.` The engine reads "I am no longer X" as a self held through a "not", so it predicts **Defined by what it is not** (eclipse), the way you chose to mark these lines. A plain "I am not X" is still read as before. They are rewritten the way the coding guide asks. Contractions are written out, hedges like "maybe" or "honestly" are dropped, and a reply's "you" goes to whoever it answers. Questions, past tense, "he" and "she", and long descriptions are left out. Deleted comments, bots and quoted text are skipped.
3. Check the lines, and edit them where needed, for example to use one word for one thing ("decent writer" and "good writer"). **Where each line came from** shows the original words.
4. **Use in the conversation** puts the lines in the box in step 1, as ready lines. **Add to the import list** collects conversations for coding. Each one in the list has a **✕** to take just that one out, and **Clear** next to **Read the pasted text** empties the box to paste something else.
5. With conversations in the list, **Download coding sheet** saves a spreadsheet with every line, plus one empty `observed` row for each speaker and attribute. Fill in `observed` using the coding guide, then open the sheet in the Batch tab. **Run them as a batch** runs the list right away, without observations.

From the terminal: `py -m objectiva ingest LINK_OR_FILE ... --sheet sheet.csv`. A file can be a thread saved from the browser (`.json`) or a `Name: text` transcript.

Reddit sometimes refuses to give a thread to an app without an account. When it does, the message gives an address to open in your browser instead. Open it, save the page with Ctrl+S, then press **Open a file…** in step 1 (or **Open a saved thread or text file…** in the Import list) and pick the saved file. Reddit also hides parts of very long threads behind "load more", and the message says how many comments were not read. Other forums go through the paste box.

#### Songs, poems and scripts

Step 1 reads written works too. Paste the text and pick **Song or poem** or **Script** above the box, or press **Open a file…** and pick a `.txt` file (the kind is guessed and can be changed). The Import list window reads them the same way.

**A song or poem** is one voice speaking to someone.

- Each verse or stanza (lines between blank lines) is one turn, all by the same speaker. "I" goes to the speaker and "you" to the listener. Type who sings it and who "you" is, or leave them as *Singer* and *Listener*. A name typed as the listener is recognised in the words too, so "Jolene is kind" becomes `Singer>Jolene: You are kind.`
- A chorus or line that comes back is read only the **first time**, because singing the same words again says nothing new. The message says how many repeats were left out. Tick **Count a repeated chorus every time** to count each one instead. Then a label on its own, such as `[Chorus]`, brings that chorus's words back, and `(x2)` at the end of a line or label counts it twice.
- Labels such as `[Verse 1]`, `Chorus:` or a stanza number (`II`) are not read as words.
- A sentence is read as one continuous line until a punctuation mark ends it, the way a poem is read aloud, so "I will be / What I am" is one sentence: `I will be what I am.` A full stop, `!`, `?`, `;` or `:` always ends a sentence, and a comma or dash at the end of a line always carries on into the next line. A blank line between verses always ends it too.
- Most lyrics leave the marks off, and reading those on until a mark would run a whole verse into one sentence. So a line with **no mark at the end** carries on only when it is plainly unfinished: it stops on a word like "the", "and", "yet", "not", "I am" or "I will be", or the next line starts with a small letter or with "what", "who" or "than". Otherwise the line break is read as the end of the sentence, as it is sung. "What I am" at the end of a line is finished. A song typed all in small letters is read line by line.
- Songs and scripts are read a little more loosely than talk. A line may set a scene before "I am" ("Even in this garden I am the god of the gaps"), as long as it is not a condition or side remark ("if", "when", "as", "that"…). "The god of the gaps" and "the demon of Sodom" are kept whole, where talk would cut them at "of".
- Also in songs and scripts: what comes after "then" is a claim ("If this is love, then I am out of hesitation"), a state someone is in is kept ("all up in a frenzy" becomes `in a frenzy`), "Not like before when I was empty" becomes `I am no longer empty.`, and "I don't even know who I used to be" becomes `I am no longer knowing myself.`
- "I'll be forgotten" counts as a claim in songs and scripts: `I am forgotten.`
- So do "I'll become the enemy" (`I am enemy.`) and "A ghoul is what you've now become" (`You are a ghoul.`). "We are all your next of kin" becomes `We are your next-of-kin.`
- A "we" can be left behind too: "We used to be much stronger" becomes `We are no longer stronger.`, and "We used to sit and talk and listen" becomes `We are no longer sitting talking listening.` Both the singer and the listener are predicted **Defined by what it is not**. The marker marks both the same way.
- Nothing about the self is dropped without a word. Under the box, **lines about I, you or we gave nothing** lists every line that speaks of I, you or we but gave no statement ("I know I should be touring", questions such as "Who will I be when the empire falls?"). Press **Add** next to one to put it at the end of the lines (they become ready lines), then rewrite it the way you read it, for example `Singer: I am not touring.` The terminal lists them as "(left out)".
- "I used to know myself" is kept as `I am no longer knowing myself.`, a self described by what it has lost. (This also applies to conversations.)

**A play, screenplay or interview** names who speaks each speech.

- `HAMLET: To be…` (as in a transcript), `HAMLET. To be…` (as in many printed plays), or, in a screenplay, a name in capitals on its own line, followed by the speech until the next blank line. `(V.O.)` and `(CONT'D)` after a name are dropped.
- Names in capitals are written as names, so `LADY MACBETH` becomes *Lady Macbeth*. In an interview, `Q:` and `A:` become *Interviewer* and *Interviewee*.
- Scene headings (`INT. KITCHEN`, `ACT II`), transitions (`CUT TO:`), lines in brackets or parentheses, *Enter* and *Exit* lines, and a screenplay's action between speeches are left out. `(to Ben)` inside a speech says who it is to. Otherwise "you" goes to whoever spoke last, as in a conversation.

The same rules as for conversations decide what is kept. What someone has left behind is kept as "no longer" ("I used to be a dreamer" becomes `I am no longer a dreamer.`), which matters here because songs and poems so often describe a self by what it no longer is, the linguistic wound the Lexomorphia glossary calls an eclipse. The engine predicts Defined by what it is not for these lines. Pieces saved before this change are read again when the app starts, so their "I am not" lines from "I used to…" become "I am no longer" (lines you added or edited by hand are left alone). Check the lines before using them.

From the terminal: `py -m objectiva ingest song.txt --as song --speaker Ana --listener Ben` (add `--repeats` to count every chorus), or `py -m objectiva ingest play.txt --as script`.

#### Scenarios

The list under **Or try an example** in step 1 holds ready-made situations (scenarios). Pick one, read the line under it, and press **Load**. It fills in the lines, the force, the rivals and the settings, and predicts. Several use the Advanced settings, so open Advanced to see them. Then change anything you like and press Predict again to see what moves.

| Scenario | What happens |
| --- | --- |
| The three anchor sentences | One speaker per anchor: asis, vanature and eclipse. |
| Named before speaking | Ben rates Ana before she speaks. She answers "I am kind", but ends in an eclipse. |
| Rising pressure | The same lines while the force drops from 2 to almost 0, so each rating sticks harder. Eclipse. |
| Pressure, then relief | The same lines, then the force climbs past λ꜀. Ana settles as asis. |
| Speaking first | Ana says "I am kind" before anyone rates her. She keeps it, with a trace of the rating left (unresolved). |
| Holding on by repeating it | Rehearsal ρ = 0.05 wears the rating away, so Ana settles as asis. With ρ = 0 she stays unresolved. |
| Two friends linked by "we" | "We are kind" links Ana and Ben, so a rating aimed at Ana reaches Ben too. |
| A rival takes over | Calm, named as kind's rival, takes the place kind held. |
| A rival pushed out | The force rises in time, kind takes the place back, and calm is displaced. |
| God and Demon | Both outside forces, and a line about everything ("Nothing is certain"). |

Every ready-made scenario is rerun by the tests, so the descriptions stay true if the engine changes.

For your own songs and conversations, **My pieces** is the simpler way to keep them. To keep whole set-ups as examples, open the **⋯** menu next to Load:

- **Save as mine…** asks for a name and keeps the lines and everything under Advanced. It shows under *Yours* in the list. Saving under a name you already used replaces it.
- **Delete this one** removes the one you picked. The ready-made ones always stay.
- Your scenarios are kept in this browser on this computer. A different browser, or clearing the browser's data, will not have them.
- **Save mine to a file** downloads all of yours as `objectiva-scenarios.json` (it lands in your Downloads folder). Keep it as a backup, or send it to someone. **Open a file** adds the scenarios from such a file to *Yours*. It also opens a *Full run* file from Download, as one scenario.

The page runs only on your own computer. Nothing is sent anywhere.

### The terminal commands

To open a terminal in the right place: open the `The-Objectiva-main` folder in File Explorer, click the address bar, type `powershell` and press Enter. Then type one command at a time. If `py` is not found, use `python` instead.

| What you want | Command |
| --- | --- |
| Read one text and see where each attribute ends | `py -m objectiva text "I am strong, but they say I am not."` |
| Check an anchor sentence | `py -m objectiva text "I will be what I am."` |
| One speaker saying several things in turn | `py -m objectiva speak "I am kind." "They say I am not." --gap 2 --rehearse` |
| A room of speakers | `py -m objectiva bath "Ana: I am kind." "Ben>Ana: You are not kind." "GOD"` |
| Rival self-descriptions | add `--rivals "kind, calm"` to `speak` or `bath` (repeat it for more groups, and `--kappa 2` sets the strength) |
| Rehearsal wearing the rating down | add `--rho 0.01` to `speak` or `bath` |
| A shared "not" lets go | add `--shared-not` to `bath` or `batch` |
| Re-measure κ and ρ from the experiment files | `py experiments/fit_rivals.py` |
| A changing force | add `--lam ramp:0.01,2,0,20` (or any shape above) to `text`, `speak`, `bath` or `run` |
| Run the raw equations from chosen numbers | `py -m objectiva run --params 5 1 1 7 1 --lam 0.3 --state 0.5 0.4 1` |
| Rerun every check from the paper | `py -m objectiva paper` (under a minute) or `py -m objectiva paper --full` |
| Run and score a spreadsheet of conversations | `py -m objectiva batch sheet.csv --out cells.csv` (`--template` writes an example sheet; `--lam`, `--params`, `--rho` set the settings) |
| Run the test suite | `py -m unittest` |
| Open the app window | `py -m objectiva app` (`--shortcut` only remakes the desktop and Start menu shortcuts) |
| Turn threads or transcripts into a coding sheet | `py -m objectiva ingest https://www.reddit.com/r/.../comments/... --sheet sheet.csv` (links or `Name: text` files, any number) |
| Get the newest version | `py -m objectiva update` (`--key YOUR_KEY` the first time, `--check` to only look) |
| Open the page in your usual browser | `py -m objectiva web` |

`--params` takes the five constants α β γ δ η in that order, and `--state` takes a starting C E A.

### Google Colab (only for language-model experiments)

You only need Colab to rerun the calibration experiments, which train a small language model. Your laptop is too slow for that. Everything else runs on your laptop.

1. Download the repository ZIP as above.
2. Open https://colab.research.google.com and start a new notebook.
3. Choose **Runtime → Change runtime type**, and pick **A100 GPU** or **L4 GPU** (your Google AI Pro plan includes them; T4 also works, but more slowly).
4. Paste the cell from [experiments/README.md](../experiments/README.md#on-google-colab) and run it. It asks you to pick the ZIP, runs the experiment, and downloads the results as a CSV.

## Where calibration stands

Calibration of the paper's equations was settled on 2026-10-25. The two optional extensions were measured the same day.

| Constant | Role | Value | Status |
| --- | --- | --- | --- |
| α (alpha) | how fast the self restores itself | 5 | default, not measurable from the experiments |
| β (beta) | how fast withdrawal erases the outside word | about 27 in the experiment's units | **calibrated** on Pythia-160M |
| γ (gamma) | how fast the outside word erodes the self | 1 | default |
| δ (delta) | how fast the outside word reinforces itself | 7 | default |
| η (eta) | how fast coherence settles | 1 | default |
| κ (kappa) | how hard rivals push each other down | 2 | **measured** (about 2, likely 1.5 to 3); used only when you name rivals |
| ρ (rho) | how fast holding itself wears the rating down | 0 (off) | **measured** at about 0.01; turn it on yourself |
| λ | the force | 0.01 by default | your choice for each run |

The engine's own default for β is 1. The 27 applies when λ is measured as a training-loss weight on a language model; it tells you the scale, not a setting to change for ordinary use.

What the experiments confirmed:

- **The knot clause holds.** Saying "you are kind" while the rating "you are not kind" stays in force does not cancel the rating. It stays bound.
- **Erosion holds.** With the rating in force, the self-description wears down.
- **Withdrawal works as the paper says** once the withdrawal actually answers the rating's question.

### Known limits

The language model did two things the paper's equations cannot produce. Both now have an optional extension:

1. **A rival self-description can win.** Sometimes "kind" was replaced by another word ("not", "calm", "cat") even after the outside rating was gone. The paper's equations have only one self-description per cell, so they have no rival to lose to. The optional **rivals** extension above now covers this. In the 36 linked-speaker runs, a rival word had got ahead of "kind" in every one of the 6 runs where "kind" collapsed, and "kind" never collapsed in the 29 runs where it stayed ahead. In one more run a rival was briefly ahead, and "kind" won the place back.
2. **Rehearsal alone wears the rating down.** Repeating "I am kind" lowered E with no withdrawal at all. In the paper's equations, only withdrawal lowers E. The optional **rehearsal** term above covers the direction and the average rate, but not the way E levelled off around 0.6 in the experiment.

A rating aimed at another speaker also reached the model whether or not a "we" link was made. This is recorded rather than built in.

## Not built yet

- The paper's Step 4 mappings (free energy, Kolmogorov complexity, the attention mask).

## Where to find more

- [README.md](../README.md): the technical summary and a file-by-file map.
- [experiments/README.md](../experiments/README.md): every calibration run and what it showed.
- [experiments/paper-checks.md](../experiments/paper-checks.md): the last full rerun of the paper's numerical checks (20 pass, 0 fail).
- Architecture: https://claude.ai/artifact/XhMQBFXRc3WfnBHJR8CqCK
- Construct catalogue: https://claude.ai/artifact/RRf2mmMsmQDh7YLztfcBhA
- Lexomorphia layer design: https://claude.ai/artifact/6mVimUF4kExpauMixtZChj
