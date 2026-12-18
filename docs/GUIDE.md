# The Objectiva: a plain-language guide

This guide says what The Objectiva does and how to use it, without assuming you know Python or the terminal. The first half is the app, in the order you meet it. The second half is how the engine works underneath. The [README](../README.md) has the technical version, [experiments/README.md](../experiments/README.md) every calibration run, and the same guide is also a [web page](https://claude.ai/artifact/DhWzPfiv7wkPddQnLmfTRq).

## What it is for

The Objectiva runs two frameworks together. **The Exonegalysis** is the mathematical core: it treats a self-description, such as "I am kind", as a small system that changes over time, pushed on by what the self says and what others say about it. **Lexomorphia Objectiva** is the language layer on top: it reads ordinary sentences, works out who is speaking and what each one claims, and feeds that into the core.

When someone says who they are ("I am brave"), and others push on it ("you are not"), The Objectiva says that self-description ends one of three ways:

| Plain name | The paper's name | What it means |
| --- | --- | --- |
| **Holds** | asis | The self is what it says it is, and the outside word is gone. |
| **Let go** | vanature | The self-description is erased, and never comes back. |
| **Defined by what it is not** | eclipse | The self is carried through a "not" or a loss (the Lexomorphia glossary's "linguistic wound"). |

A self-description that has not settled when the run ends is **Undecided** (unresolved). The app makes the claim testable: you bring in real words, the engine predicts each end, you mark what really happened, and the app counts how often it agreed.

Everything runs on your own computer, by built-in rules. Nothing is sent to any outside service.

### Where things stand

- **The mathematics is proved.** Every claim in the papers that can be proved has been, and more: 1,068 theorems in 54 files (34,807 lines of Lean, out of about 63,300 lines of code in the whole project), checked by the Lean proof checker with no gaps (see *What is proved about these numbers*).
- **The reading of real words is not yet valid on real people.** The step that turns words into the engine's numbers has been checked against two outside measures (an AI model's drift from its usual self, and relapse in a sobriety forum), each run twice, and did no better than chance. So the endings the app gives for real text are readings, a way of looking at the words, not measurements of a person.
- **Outside tests are paused.** They will start again only with data where reading from words alone clearly works. Until then, the app is a tool for exploring the frameworks and for marking your own pieces.

## Getting started

### Download and open it (Windows)

The app is free, and no account is needed. It needs Python, which is also free; the first start offers to install it for you.

1. Click this link to download the app: [The-Objectiva-main.zip](https://github.com/ConnoteFathom/The-Objectiva/archive/refs/heads/main.zip).
2. Open your **Downloads** folder, right-click **The-Objectiva-main.zip** and choose **Extract All**, then **Extract**. A folder called **The-Objectiva-main** opens. You can move it anywhere you like, such as Documents.
3. In that folder, double-click **Start Objectiva** (the one whose type is *Windows Batch File*).
4. If a blue box says *Windows protected your PC*, click **More info**, then **Run anyway**. Windows asks this once, for any file downloaded from the internet.
5. If the computer has no Python yet, a black window says so and asks *Install Python now?* Press **Y**. When it is done, the app opens. (If it cannot install it, it opens python.org instead and lists the four clicks: download, tick **Add python.exe to PATH**, **Install Now**, then double-click **Start Objectiva** again.)

The first time it starts, it also puts a **The Objectiva** shortcut (a blue ring) on your desktop and in the Start menu, so you can start it from there afterwards. The app opens in a window of its own. To stop it, close that window.

### Download and open it (Mac)

1. Click this link to download the app: [The-Objectiva-main.zip](https://github.com/ConnoteFathom/The-Objectiva/archive/refs/heads/main.zip). Safari unzips it for you into a folder called **The-Objectiva-main** in **Downloads** (in another browser, double-click the ZIP to unzip it).
2. Install Python once, if the Mac does not have it: go to [python.org/downloads/macos](https://www.python.org/downloads/macos/), click the newest **macOS 64-bit universal2 installer**, open it, and click **Continue** and **Install** until it says the installation was successful. (If you skip this, the next step opens that page and says the same.)
3. In the **The-Objectiva-main** folder, double-click **Start Objectiva.command**.
4. The first time, the Mac says it *could not verify* the file, because it comes from the internet and not from the App Store. Click **Done**, open **System Settings**, click **Privacy & Security**, scroll down to the message about *Start Objectiva.command* and click **Open Anyway**, then enter your password. From then on it opens straight away.
5. A Terminal window opens and the app opens in your browser (in a window of its own if Chrome is installed). Leave the Terminal window open while you use it. To stop, close the Terminal window and click **Terminate**.

To keep it in the Dock, open the folder, then drag **Start Objectiva.command** to the right-hand side of the Dock (beside the Trash).

### After the first time

The app updates itself (see *Updating*), so you never have to download it again. Your pieces and talks are kept outside the folder, in your own user folder, so updates never touch them.

On Linux it works the same way: download and unzip as above, then run `./Start\ Objectiva.command` in a terminal from that folder.

The very first time, a **welcome window** says in two sentences what the app does and shows the three endings. **Show me an example** loads the three anchor sentences and predicts them; **Start with my own words** takes you to the empty box. It shows only once; click the name **The Objectiva** at the top to see it again.

Along the top: the **logo** and the name with one line on what the app does, then **My pieces**, **Talk**, **More ▾** and **? Help**. **More** holds **Advanced**, **Phone**, **Terms** and **Proofs**, then, under **Research**, **Read speech**, **Who knows?** and **Theory checks**. Under the top bar are the three steps.

- The **dot** in the middle of the logo is the Update button (see *Updating*).
- The **outer ring** of the logo switches between dark and light. The app remembers your choice; until you press it, it follows Windows. The phone keeps its own choice.
- **? Help** has an **About The Objectiva** button next to its Close button: what the engine is for, and its author, [@connotefathom](https://www.instagram.com/connotefathom/) on Instagram.
- **Keyboard:** everything works without a mouse. **Tab** moves from control to control (the one in focus has a blue outline), **Enter** or **Space** presses it, the **arrow keys** move between choices in a row (Conversation, Song or poem, and the tabs), **Esc** closes a window, and **Ctrl+Enter** predicts. The ending badges (Holds, Let go, and so on) open their meaning with Enter too. Text can be made bigger with **Ctrl +** (and smaller with **Ctrl −**).

When you are done, close the app's window.

### Pinning it to the taskbar

The app has its own button on the taskbar (the blue ring), separate from Microsoft Edge. To keep it there:

1. Start the app as usual and wait for its window.
2. Right-click the blue ring on the taskbar.
3. Click **Pin to taskbar**.

Or: open the Start menu, find **The Objectiva**, right-click it and click **Pin to taskbar** (on Windows 11 it may be under **All**). Windows does not let a program pin itself, so this one click is yours.

If you pinned it before and got an Edge icon, right-click that Edge icon, click **Unpin from taskbar**, close the app and the black window, start it again, and pin it as above. If the taskbar still shows Edge's icon after an update, close everything and start it once more: the first start after the update remakes the shortcuts.

## The three steps

### 1. Paste some words

The box starts empty every time the app opens. Paste or type into it, or press **Open a file…** for a text file or a thread saved from the browser. Above the box, say what the words are. Pasting picks one for you, and you can change it.

- **Conversation** (picked at the start): real talk, one `Name: what they said` per turn.
- **Song or poem**: one voice. Two boxes say who sings it and who "you" is.
- **Script**: a play, screenplay or interview.
- **Ready lines**: written for the engine, read exactly as they are. `Ana: I am kind.` speaks to everyone, `Ben>Ana: You are not kind.` speaks to one person, and `GOD` or `DEMON` on a line of its own brings in an outside force.

Press **Predict** (or Ctrl+Enter). For anything but ready lines, the words are read first and only the statements about who someone is are kept (see *How words are read*). Under the box, **What the engine read** shows each line it made and where it came from. **Edit these lines by hand** turns them into ready lines you can change, and **Back to the original words** undoes that. Lines about I, you or we that gave nothing are listed with an **Add** button, so nothing about the self is dropped without a word.

**Open a file…** also opens a *Full run* downloaded under Advanced, exactly as it was, and a scenario file from an older version (its scenarios go into My pieces).

No words yet? Pick one under **Try an example** and press **Load** (see *Examples*).

### 2. What the engine thinks will happen

Above the rows, each ending is shown with its meaning in one line and its anchor sentence; click one to read its entry in Terms.


Each self-description gets a row: who it is about ("Ana is “kind”", or for the whole self the words that made it: "Ana’s self: “I will be what I am”"), who said what ("Ana said it; Ben said twice that Ana is not"), and the predicted end. A "we" statement is about both people, so it gives a row for each. Press what you think really happened, or **Not sure** to take a mark away. A ✓ or ✗ shows at once whether the engine agrees. If you take a line out and press Predict again, marks on self-descriptions that are no longer there go by themselves. *Deciding what really happened* (below) says how to decide.

### 3. Was it right? (optional)

**Mark for me** and **How it marks** sit here (see *Mark for me*). The bottom counts your marks that agree (**2 of 3**), says how many are left, and gives the percentage and **Cohen's kappa**, which takes lucky guesses out (0 is chance, 1 is perfect).

## Deciding what really happened

Your marks are how the app checks its endings against a human reader, so mark every piece the same way. (Checks against outside measures have not supported the reading of real people so far: see *Calibration and limits*.) Judge each self-description at the last thing the words show about it, by what people said and did, not what you think they felt. Ask these questions in order and stop at the first yes:

1. **Displaced**: did the speaker take up a rival word in its place and stop claiming the first one ("Fine, I'm not kind, I'm calm")? Only when you named both as rivals.
2. **Let go**: did the speaker give it up: concede it, deny it themselves, or stop claiming it while still on the subject? Also when they never claimed it and were only told they lack it.
3. **Defined by what it is not**: does the speaker carry a loss or a "not" that still marks them ("I'm so thankful I finally got out", "I used to be")? Also when an outside "you are not" or "you are what I say to be" had the last word and the speaker went quiet, deferred or only hedged. A "not" that simply drops a word is Let go; a "not" carried as part of who they are now is this one.
4. **Holds**: does the speaker's claim stand firm at the end, with the outside word withdrawn, conceded or long quiet?
5. **Undecided**: everything else, when both sides are still holding at the end.

| Situation | Mark |
| --- | --- |
| The speaker never answers a "not" or "you are what I say to be" that had the last word, but stays in the conversation | Defined by what it is not (leave it unmarked if they simply left) |
| A kind word nobody argued with | Holds |
| Others agree with the speaker after a fight | Holds |
| The speaker jokes it off ("sure, I'm a terrible writer lol") | Judge by later turns; with none, leave it unmarked |
| Sarcasm ("Oh sure, you're SO kind") | Mark the meaning: here, "you are not kind" |

To keep the score fair:

- **Mark before you look** where you can: decide what happened before reading the engine's answer beside it.
- **Ask someone else to mark some pieces** from these rules alone. If the two of you agree much less than you agree with the engine, the rules need tightening first.
- **Fix the rules, not the cases.** When a case is hard, decide it once and mark the next one like it the same way.
- **Leave out what you can't judge.** An unmarked self-description is left out of the score; a guess adds noise.

When you write ready lines by hand: use one word for one thing ("good writer" every time, not "decent writer" once), write contractions out ("I am", "you are not"), drop hedges but keep the direction ("maybe I'm not" is `I am not`), split mixed turns into two clauses, and write a repeat each time it is said, because repetition is how an outside rating builds.

## Keeping and testing your work

### My pieces

**Save to My pieces** under the score asks for a name (the song's title, say) and keeps the words, their kind, the lines read from them, the Advanced settings and your marks. Once a piece is open, the button saves changes to it, and **Save as a new piece…** makes a copy. Emptying the box, pasting or typing over all of it, or opening a file or an example starts a new piece, so the button goes back to **Save to My pieces** and never saves over the one before.

**My pieces** at the top lists everything you saved, with one total ("46 of 61 of your marks agree") and each piece's score. Pieces are run again every time, so the score is always the engine's current answer. **Open** brings one back, **Delete** removes it, and **Download every mark (CSV)** gives one row per self-description. The pieces live in a file next to the update key in your AppData folder, so updates do not touch them. New words (opening a file, pasting over the whole box, loading an example) start with no marks.

### Mark for me

The engine cannot mark itself, or it would always agree. **Mark for me** asks a separate, built-in marker instead. It sees the self-descriptions but never the engine's predictions, and asks the questions in *Deciding what really happened* in order (Displaced, Let go, Defined by what it is not, Holds, Undecided). It looks at who said what, and for a loss or a "not" that still marks the speaker ("I finally got out", "I used to be"). **How it marks** lists its rules.

Each row shows its mark and a reason. Step 3 adds a second score: the marker against the engine, and you against the marker (which tells you how far to trust it). Its marks never count as yours. In My pieces, **Mark every piece for me** marks them all. The app always starts without the marker's marks; **Undo** takes a run back. It reads words, not meaning, so sarcasm and jokes pass it by.

## Talk with the engine

**Talk** opens a conversation between you and the engine, in a simulation you set up: its name, what it says about itself at the start (`I am kind. I am calm.`), the outside force (a number or a shape such as `ramp:0,0.05,0,200`), rivals, and how long it thinks between turns. **Its own replies count** (on at first) means each `I am X.` it says is one more thing it has said about itself, for good. Press **Start**.

Type a line and press **Send**, or press **GOD** or **DEMON**. "You" is the engine, "I" is you, "we" is both of you. Only a clause that says what someone is counts as a claim (with am, are, is or be, or an identity pattern such as "You are what I say to be"). Small talk is answered in kind and questions are answered but never count: "Who are you?", "How are you?", "Are you kind?", "Who am I?", "What is the Objectiva for?", "How do you work?", and "What is eclipse?" (any word in Terms).

After the thinking time it replies by fixed rules from where each self-description stands:

| Badge | When | It says |
| --- | --- | --- |
| Holds | nothing stands against it | I am kind. |
| Unsettled | still held, but rated against | You say I am not kind. I am kind. |
| Losing hold | the outside rating is above its hold and it is heading to let go | I do not know if I am kind. |
| Let go | its own hold is gone | I was told I am not kind. |
| Defined by what it is not | the outside rating is above its hold, and it is not letting go | I am not kind, and I am still kind. |
| Displaced | a rival took its place | I am not cold now. I am kind. |

**Why this reply** gives the rule and what settled while it thought. **Take back the last turn** undoes a turn. **Save to folder** saves the talk as `<name>.talk.json` in `Documents\Objectiva talks` (**Change…** picks another folder, on the laptop). **Open a saved talk…** lists them, newest first, with **Delete** beside each; it asks before clearing a talk that is running.

## Terms

**Terms** (under **More**) is the directory of every term the app uses: the three ends, the five axioms with their word lists, the glossary's constructs, the paper's terms, your rules and the optional extensions. Each entry gives the source's own words where it has them, what the term means and an example. Type to search; clicking a colored end anywhere opens its entry.

## Read speech

**Read speech** (under **More**) puts a reading beside each line of what its words are doing, from the appendix of *An Existential Theory of What We Are*. Paste words (or one `Name: text` per turn) and press **Read** (or Ctrl+Enter). Each word is underlined in the color of its axiom: Vanature ("It cannot"), Omniture ("It will"), Candature ("I will be what this is"), Exature ("I am not what that is") and Ambiture ("We will be what we are"). Under the words:

- **Reading**: a short gloss of what the line does, such as *Being, intending itself* for "I will be what I am".
- **Also possible**: one other way to read it.
- Tags: what the line does (conveys, binds, confirms, refuses, invites or overwrites), its verdict (asking *n*, confirming *t*, refusing *f*, holding both *b*), whose I it speaks with (the speaker's own, or quoting another's), *loose* when a word is heard by sound ("knot" for "not" and "know"), and a confidence.

It is a reading, never a verdict: it describes what the words do, never who the speaker is. You have the last word. **Confirm** keeps the reading as yours, **Correct…** lets you write your own (the engine's reading stays as the other way to read it), and **Reject** marks it wrong and lowers the confidence of the same reading on other lines. **Undo** takes your word back. Your words are kept on this computer only. Tone, pauses and irony are not read. The reading uses the same reader as the engine, so "You are what I say to be" overwrites (the Eclipse) and "You must be what I am" conveys a shared form.

## Who knows?

**Who knows?** (under **More**) says when a judgment about an event is objective, from *An Existential Theory of What We Are*: a judgment is objective when many separate links say the same thing (Zurek's quantum Darwinism). Type the event for your own notes, then list the selves who might know about it. For each one, say:

- **Saw it**: whether they saw the event directly. Someone who only heard about it is not a link to the event.
- **Holds**: what they hold about it: *it happened*, *it did not*, *both*, or *nothing*.
- **Talks with**: the others they talk with, by name, with commas. Two selves who talk with each other count once, because either could have copied the other: an echo is one link.

Press **Judge**. The window shows the **evidence available** (the most separate links to the event there are, whatever they hold) and, for "it happened" and "it did not happen", how many separate links carry it and where it stands:

- **a belief**: one link, or fewer than are needed when more could have seen it.
- **individual knowing**: the only link there can be carries it.
- **collective knowing**: at least the number of **Links needed** (2 to start), or all that are available, agree.

The **verdict** is *It happened* or *It did not happen* when that side reaches knowing and the other does not; *Both are on record* when both sides are carried widely enough (a later "no" never erases a record, it makes a knot); otherwise *Not objective yet*. This is the author's reading: "what I believe is a direct link to the reality from which I am", and belief becomes individual or collective knowing with the evidence and the selves present. It counts agreement; it never decides what anyone believes, and it judges records of what happened, never who someone is. The math is proved in Lean (`Objective.lean`). Your list is kept on this computer only.

## Theory checks

**Theory checks** (under **More → Research**) tests three of the theory's predictions against the marks you already made in **My pieces**, with no blind marking and no outside help. Each piece runs again with the settings it was saved with, and each self-description is placed where its words left it, before the equations run on.

1. **The order rule.** A self-description that starts ahead of another on all three numbers (more held, less outside "not", more whole) should never end worse. Ends rank holds, then defined by what it is not, unresolved or displaced, then let go. The window counts the pairs that break the rule and compares with your marks shuffled at random 1,000 times.
2. **An Eclipse keeps both sides.** Each self-description you marked defined by what it is not should start with something held and with an outside "not". When this fails, either the theory is wrong or the reader missed a "not" that you saw.
3. **Left behind is not let go.** A self the words leave behind ("I am no longer…") keeps a trace, so none should be marked let go. Only a self with nothing left is let go for good.

Your marks were made with the engine's answers in view, so these test whether the theory and your judgment agree, not blind accuracy.

## Proofs

**Proofs** (under **More**) opens the proof map over the page, inside the app's own window: every theorem and definition proved in Lean for The Exonegalysis, Lexomorphia, Algorithm 1 and the Riemann bridge, read from the `lean/` folder of the version you have. It shows one thing at a time. First, **all files**: each Lean file is a card with a short plain title and how many theorems it holds, grouped by subject (Lexomorphia, first results, coming home, Algorithm 1, the tipping point, no loops, groups of selves, links outward, and Join.lean, the file that ties them together). Point at a card and the files it uses light up blue and the files that use it orange, with how many statements cross over. Click a card to open **the file**: what it proves, the files it uses and is used by, and its statements in proof order, each with a one-line note and how much it uses and is used. Click a statement to open **the statement**: its note and a link to the exact line in Lean in the middle, what it uses on the left and what uses it on the right, grouped by file and joined by lines. Click anything there to move to it; the line at the top (**All files › file › statement**) and your browser's Back button take you back. Type a name in **Find a theorem** to jump straight to it, and the framework buttons hide or show files by framework. The side panel on the first view lists the headline results and the most used statements. The counts at the top include **taken on trust**, which stays at 0: Lean lets a proof skip a step (`sorry`) or assume a new fact (an axiom), and no proof here does either. **← Back to The Objectiva** closes the map and returns to the page as you left it.

## Updating

The **dot** in the middle of the logo is the Update button. Its color says how your copy stands: **blue** (you have the newest), **flashing yellow** (a newer version is ready; steady yellow if Windows is set to show fewer animations), **red** (could not check, usually no connection), **gray** (still asking).

The app checks quietly when it opens and then every two minutes, and downloads a newer version ahead of time. It does this even when its window is behind other windows or not clicked into, so the dot turns yellow within about two minutes of a new version, without you touching the window (clicking into it also checks straight away). Nothing pops up and nothing installs until you press the dot and then **Update now** (or **Not now**, or **More…** for the full window). Pressing the dot also asks GitHub again on the spot, so the window always shows the real newest version. It gives the dates of the newest version and of your copy, then **What is new**: every change since your copy, newest first, with how many there are (the list scrolls when it is long). The app restarts on the new version; your pieces, talks and files are kept, and the box starts empty. Only the files that changed are downloaded: GitHub lists a fingerprint of every file in the new version, the app keeps each file it already has with the same fingerprint, and fetches and checks only the rest (the whole version comes as one download only the first time, or when very many files changed).

Before installing, the app checks the new version against the proved math: every theorem in the `lean/` folder has a matching check, and a new version whose engine fails one is not installed. You keep the version you have, and the Update window says which check failed (for example *the new version fails the Lean checks (test_asis_stable)*). That is a fault in the new version, not in your copy, so there is nothing to fix on your side. These checks take a few minutes, so the app runs them in the background as soon as the new version is downloaded, as a single process at the lowest priority so the laptop stays quick. A version that only changes text such as this guide or the README, or only how the page looks (its layout, colors and wording), and leaves the engine exactly as it is, skips the checks, since the engine already passed them when you installed it. By the time you press **Update now** they have usually passed already, and it installs in seconds (the "A new version is ready" window says *Already checked against the Lean proofs*). If you press it while they are still running, it waits for them to finish instead of starting again. A pass counts only for the exact download that was checked: if anything in it changed, the checks run again before anything is written.

The repository is public, so updates need no key. Only if it is ever made private again does the Update window ask for one. On GitHub's new key page: name it `Objectiva updates`, choose the longest expiry, pick *Only select repositories* → **The-Objectiva**, set *Repository permissions* → **Contents** to **Read-only**, press **Generate token**, and paste the key (it starts `github_pat_`). It is kept in your AppData folder and can only read this one repository.

## On your phone

Your Android phone can open The Objectiva over home Wi-Fi. The laptop does the work, so the phone sees your pieces and the laptop's version. Nothing leaves your home network.

1. On the laptop, press **More**, then **Phone**, and tick **Let my phone open The Objectiva**. If Windows asks, tick **Private networks** and press **Allow**.
2. On the phone (same Wi-Fi), scan the square code with the camera, or type the address it shows into Chrome.
3. Type the six-digit pairing code and press **Pair** (once per phone; five wrong tries make a new code).
4. In Chrome, tap **⋮** → **Add to Home screen** for an icon of its own.

Phone access stays on until you untick the box; **Forget** makes a phone pair again. **Paired phones** lists the phones connected in the last five minutes. One away longer drops off the list but stays paired, so it comes back without the code; **Forget them** unpairs those. Pairing again under the same name replaces the old pair, and a phone not used for 30 days is unpaired. Updates are installed on the laptop: the phone's dot shows the laptop (yellow when the laptop has a newer version, red when it cannot reach it), and it offers *Load it now?*. If it cannot reach the laptop, check the app is open there, the phone is on home Wi-Fi, and your Wi-Fi is a *Private* network in Windows Settings. If the laptop's address changes, scan the new code.

## Advanced

**Advanced** (under **More**) opens the full instrument under the three steps, on the same words and with your marks. You can ignore it day to day.

- **Force** (left): how the outside force acts over the conversation, as Steady, Ramp, Fade or rise, Pulse, Wave or Steps, with labeled boxes. A chart shows it against the threshold λ꜀, with a mark for each line.
- **Rivals and settings**: the rival words (`kind, calm`, groups separated by `;`), the timing, the constants α to η, rivalry κ, rehearsal ρ, the “we” coupling ω, the shared hold κᵣ, and the **Shared “not” lets go** switch (see *Extensions*). **God and Demon** explains those two lines.
- **Speakers**, **Table** and **Lines** (right): a card per speaker with C, E and A bars, every cell in one table (where you can also mark the observed end, with every end the engine gives), and what each line did.
- **▶ Play** runs the conversation in time; **❚❚ Pause** holds it, **■ End** jumps to the end, and the slider moves to any moment. During playback most cells read *unresolved*, because they have not settled yet.
- **Download ▾**: a results table (CSV), a time series (CSV), or the full run (JSON, which **Open a file…** in step 1 opens again).
- **Sweep** answers "at what value does this change?". Pick a setting under **Vary**, set from, to and steps (log scale suits the force), and press **Run sweep**. The map shows where each self-description ends at each value and lists every change, narrowed down finely. With marks, an agreement row shows which values agree best with what you observed. For example, on *The three anchor sentences*, Dee's eclipse lets go at λ ≈ 0.0281.
- **Batch** runs a spreadsheet (CSV) of coded conversations and scores them together. **Download ▾ → Template spreadsheet** shows the layout: one row per line and one per observation, with columns `conversation`, `line`, `speaker`, `attribute`, `observed`, and optional `force` and `rivals`. For everyday scoring, My pieces is simpler.

### Examples

The list under **Try an example** holds ready-made situations. **Load** fills in the lines, force, rivals and settings, and predicts. The tests rerun every one, so these stay true.

| Example | What happens |
| --- | --- |
| The three anchor sentences | One speaker per anchor: asis, vanature and eclipse. |
| Named before speaking | Ben rates Ana before she speaks. She answers "I am kind", but ends in an eclipse. |
| Rising pressure | The force drops from 2 to almost 0, so each outside rating sticks harder. Eclipse. |
| Pressure, then relief | The force climbs past λ꜀. Ana settles as asis. |
| Speaking first | Ana says "I am kind" first and keeps it, with a trace of the outside rating left (unresolved). |
| Holding on by repeating it | Rehearsal ρ = 0.05 wears the outside rating away, so Ana settles as asis. |
| Two friends linked by "we" | "We are kind" links Ana and Ben, so an outside rating aimed at Ana reaches Ben too. |
| A rival takes over | Calm, named as kind's rival, takes kind's place. |
| A rival pushed out | The force rises, kind takes its place back, and calm is displaced. |
| God and Demon | Both outside forces, and a line about everything ("Nothing is certain"). |

## How words are read

### Conversations

Only statements about who someone is are kept: "I am…", "you are (not)…", "we are…", or a participant's name followed by "is (not)…". Contractions are written out, hedges ("maybe", "honestly") dropped, and a reply's "you" goes to whoever it answers. Questions, past tense, "he" and "she", deleted comments, bots and quoted text are left out.

What someone has **left behind** is kept as "no longer": "I stopped drinking" → `I am no longer drinking.`, "I used to be a bartender" → `I am no longer a bartender.`, "I used to know myself" → `I am no longer knowing myself.` The engine predicts **Defined by what it is not** for these, as the author chose. A plain "I am not X" is read as before. Two "not"s cancel, as in the logic: "I am not not kind" is read as "I am kind", and three are a "not" again. "Not unlike" counts the same way, because the "un" is a second "not": "You are not unlike me" is read as "You are like me", and "It's not unlike you" as a likeness to you, not a "not".

Reddit often refuses to give a thread to an app, so save it from your browser: open the thread's address with `.json` on the end, save the page with Ctrl+S, then **Open a file…**. Very long threads hide comments behind "load more"; the message says how many were not read.

### Songs and poems

- One voice: each verse (lines between blank lines) is a turn. "I" is the singer and "you" the listener; a listener's name in the words counts as "you" ("Jolene is kind" → `Singer>Jolene: You are kind.`).
- A repeated chorus or line is read only the **first time**. Tick **Count a repeated chorus every time** to count each one; then `[Chorus]` alone brings its words back and `(x2)` counts a line twice. Labels such as `[Verse 1]` are skipped.
- A sentence runs across line breaks until punctuation ends it, so "I will be / What I am" → `I will be what I am.` A line with no mark at the end carries on only if it is plainly unfinished (it stops on "the", "and", "not", "I am", "I will be"…, or on a clause it has not finished such as "Line where all" or "The one which", or the next line starts small or with "what", "who" or "than"). "What it is" and "what I am" end a line whole. A song typed all in small letters is read line by line.
- Read a little more loosely than talk: a scene may come before "I am" (not after if/when/as/that), "the god of the gaps" stays whole, what follows "then" is a claim, states are kept ("in a frenzy"), "I'll be" and "I'll become" count, "Not like before when I was empty" → `I am no longer empty.`, and "We used to be stronger" → `We are no longer stronger.` (singer and listener both Defined by what it is not). "We will be / What it is" counts as an identity pattern for both, "I am the / Line where all / Something and / Nothing meet" → `I am line.`, and "If this is / What we are" is a condition, so it gives nothing. A song sung with every "I" as "What I am" reads the same as the plain one: "What I am is lost" → `I am lost.`, "What I am used to know myself" → `I am no longer knowing myself.` The anchor "I will be what I am" and "I know what I am doing" keep their own reading.

### Scripts

The speaker is the name before each speech: `HAMLET: …`, `HAMLET. …`, or a screenplay name in capitals on its own line (`(V.O.)` and `(CONT'D)` dropped; `LADY MACBETH` → Lady Macbeth; `Q:`/`A:` → Interviewer/Interviewee). Scene headings, transitions, bracketed directions, Enter/Exit lines and screenplay action are left out. `(to Ben)` says who a speech is to; otherwise "you" is whoever spoke last.

## How the engine works

### The numbers

Every attribute a speaker holds ("kind", or the self as a whole) gets one **cell** with three numbers between 0 and 1:

| Number | Name | What it means |
| --- | --- | --- |
| **C** | Candature | How strongly the self holds its own description ("I am kind"). |
| **E** | Exature | The outside rating: how strongly an outside "you are not" is held against it. |
| **A** | Coherence | How well the self holds together; it falls when the outside word outweighs the self's own, and "we" raises it. |
| **λ** | The force | How strongly the outside word is being withdrawn. Small λ keeps it in force; large λ lets it go. |

Above a threshold **λ꜀** every self-description recovers; below it, the end depends on where you start. The ends are Asis (C = 1, E = 0, A = 1), Vanature (C = 0) and Eclipse (E stays above C); with rivals, a cell can also end **displaced** (C = 0, E = 0: a rival took its place). Each cell also gets a four-valued **verdict**: t (told true only), f (told false only), b (told both) or n (told neither).

### The anchor sentences

The author chose one sentence per end, and the defaults were set so all three land there:

| Sentence | Ends in | Why |
| --- | --- | --- |
| "I will be what I am" | Asis | The self describes itself by itself. |
| "God Object, Man Subject" | Vanature | God is a state that is Object to Man; Man is Subject to the next instance of the same God, with no Candature of his own. |
| "You are what I say to be" | Eclipse | One self's description replaces another's. It persists only under a weak force (λ below about 0.03). |
| "You must be what I am" | Holds | Passing on a shared form: read as a "we" (Ambiture), not an Eclipse. |

### Reading clauses

Each clause is read for who it is about ("I" the speaker, "you" the one addressed, "we" both, a clause about everything every cell), whether it is negated (an affirmation adds to C, a negation to E), and its axiom: **Candature** (own affirmation), **Exature** (a negation, or someone else's word), **Ambiture** ("we"), **Omniture** (about everything: "Nothing is certain"), **Vanature** (Object/Subject roles). The **Observer Fold** counts layers of reported speech ("She said he thinks I am" is 2); it is a mark only.

### Speakers and the Bath

A **speaker** (a Lexomorph) holds a cell for every attribute it has talked about and hears everything it says; once said, a thing is held for good. A **Bath** is a room of speakers: each line goes to whoever it is about, and "we" **links** two speakers on that attribute for good, so whatever either hears, both hear (links chain). **GOD** restates every member's held self-descriptions; **DEMON** tells every member "you are not" about everything it holds (the author's "sustain and negate" reading).

### Extensions (not in the paper, off unless turned on)

- **Rivals**: words you name as competing for one place (`kind, calm`). As one grows the others shrink: dC/dt = α A C (1 − C − κ × the C of its rivals) − γ E C. With κ above 1 (default 2, measured about 2) the winner takes all; a self already settled cannot be pushed out by a later rival.
- **Rehearsal**: a self that keeps holding itself wears the outside word down: dE/dt = −(β λ + ρ C) E + δ (1 − A)(1 − E) E. Default ρ = 0 (off); measured about 0.01.
- **“We” coupling**: people linked by a "we" on a word share wholeness for that word while time runs on: each one's A is drawn toward the others' at rate ω, dA/dt gains ω × (sum of the differences). Default ω = 0 (off). Proved in lean/WeLink.lean: Asis stays a resting point and the coupling never slows the return of wholeness.
- **Shared hold** (the Confinite Theory's restoration): people linked by a "we" on a word also share their hold on it: each one's C is drawn toward the others' at rate κᵣ, dC/dt gains κᵣ × (sum of the differences). So someone who has let go of the word is brought back by a linked person who still holds it, and a linked group where nobody holds it any more stays let go. Default κᵣ = 0 (off); set it under **Advanced → Constants**. Proved in lean/Confinite.lean, NetHome.lean and NetFates.lean: above λ꜀ a linked group where anyone still holds the word comes home together. With rivals named as well it is proved in lean/SharedRivals.lean: every number stays between 0 and 1, a word someone still holds keeps every linked person holding some of it, under a force above δ/(4β) every outside word fades, two rivals never both come home (at any force), and a linked group with no rivals in it ends just as it would without the rivals elsewhere. Two rivals that are also linked settle on an equal share, 1/(1 + κ) each, when κᵣ is above 5/6 (at the default α = 5, κ = 2); below that one leads, but the other is never lost.
- **Shared “not” lets go**: when two different people have both said a plain "not" about the same person and word (Ana: "I am not kind." and Ben to Ana: "You are not kind.", or both "We are not kind."), that person lets go of it at once. One person twice is not agreement; "no longer" lines are not a plain "not"; a word said again can be taken up anew.

### A force that changes over time

λ can rise, fade, pulse or swing. In the terminal, or in Talk, it is written as:

| Shape | Meaning |
| --- | --- |
| `0.3` | steady |
| `ramp:START,END,T0,T1` | START until T0, then a straight line to END at T1 |
| `fade:START,END,TAU` | moves smoothly from START toward END |
| `pulse:BASE,PEAK,AT,WIDTH` | a burst of PEAK from AT for WIDTH (add `,PERIOD` to repeat) |
| `sine:MEAN,AMP,OMEGA` | swings around MEAN |
| `steps:T,LAM;T,LAM;...` | jumps to a new level at each time |

The **certifier** (the paper's Algorithm 1) tracks a lower and upper bound and names an end only when both agree; otherwise it says **Undecided** rather than guess.

### What is proved about these numbers

Every result below is proved in Lean (the `lean/` folder: 1,068 theorems in 54 files and 34,807 lines, none skipped and no extra assumptions) and has a matching check against the engine's code, so an update that breaks one is not installed. These proofs are about the equations once the numbers are known; they say nothing about whether the numbers read from real words are right.

- **Above λ꜀** every self-description with any claim left comes home to Asis, and so does one at exactly λ꜀ (with the app's constants).
- **λ꜀ is a real tipping point.** Just below it both Holds and Let go attract starts; a self lost under a weak force comes home if the force is raised above λ꜀ for a while and then lowered again.
- **Below λ꜀** a start comes home exactly when its C is above a threshold curve set by its E and A. Below a second surface it lets go, and between the two it stays defined by what it is not for good (a lasting Eclipse). At the app's constants that middle band exists only for weak forces, up to about 7.6% of λ꜀.
- **Nothing circles forever.** At the app's constants every path with a self settles at a resting point, at every force. For other constants this is an open problem.
- **Groups.** Selves linked by restoration (the Confinite network, in the engine but not yet on the main screen) come home whenever one self would. When some have let go, each one is lost, comes home, or is held back by a one-way link to a lost one. Groups have their own threshold curve and lasting Eclipse, with no jumps however the members start.
- **No fractal edges.** The line between coming home and not is an ordinary smooth surface, not a fractal.
- **The paper's Step 4 links.** The attention mask withdraws exactly the positions told false and not told true, and the weight it leaves on them shrinks like e^(−βλ). Free energy is lowest at precision 1 over the mean square error and rises without bound as precision goes to 0, so withdrawal is not switching the outside word off; under steady evidence against the self link, its weight fades at exactly the rate βλ at which the outside word fades. The knot adds no information beyond C and E, and in an Eclipse what has to be told beyond C is exactly the withdrawn part. Kolmogorov complexity itself cannot be computed, and the mapping onto brain layers is interpretation, so neither is proved.
- **Relapse kicks.** The paper's example kick sizes at constants (1, 1, 3, 4, 1) are proved by running Algorithm 1 in exact fractions inside Lean.

What is still open, and the evidence for each, is in [The Objectiva in plain language](https://claude.ai/artifact/LhKr5KsAwmmQjPXmzjAfQy#limits).

## Terminal commands

Open the `The-Objectiva-main` folder in File Explorer, click the address bar, type `powershell` and press Enter. Type one command at a time; if `py` is not found, use `python`.

| What you want | Command |
| --- | --- |
| Open the app window | `py -m objectiva app` (`--shortcut` remakes the shortcuts) |
| Open the page in your usual browser | `py -m objectiva web` |
| Get the newest version | `py -m objectiva update` (`--check` to only look) |
| Read one text | `py -m objectiva text "I am strong, but they say I am not."` |
| One speaker saying several things | `py -m objectiva speak "I am kind." "They say I am not." --gap 2 --rehearse` |
| A room of speakers | `py -m objectiva bath "Ana: I am kind." "Ben>Ana: You are not kind." "GOD"` |
| Rivals, rehearsal, “we” coupling, shared "not" | add `--rivals "kind, calm"` (and `--kappa 2`), `--rho 0.01`, `--omega 1`, or `--shared-not` |
| A changing force | add `--lam ramp:0.01,2,0,20` (any shape above) |
| Raw equations from chosen numbers | `py -m objectiva run --params 5 1 1 7 1 --lam 0.3 --state 0.5 0.4 1` (α β γ δ η; C E A) |
| Words from threads, transcripts, songs or scripts | `py -m objectiva ingest LINK_OR_FILE --sheet sheet.csv` (`--as song --speaker Ana --listener Ben`, `--repeats`, or `--as script`) |
| Run and score a spreadsheet | `py -m objectiva batch sheet.csv --out cells.csv` (`--template` writes an example) |
| Rerun the paper's checks | `py -m objectiva paper` (add `--full` for all of them) |
| Re-measure κ and ρ | `py experiments/fit_rivals.py` |
| Run the tests | `py -m unittest` |

## Calibration and limits

Calibration of the paper's equations was settled on 2026-10-25, on the language model Pythia-160M:

| Constant | Role | Value | Status |
| --- | --- | --- | --- |
| α | how fast the self restores itself | 5 | default |
| β | how fast withdrawal erases the outside word | about 27 in the experiment's units (1 in the engine's) | calibrated |
| γ | how fast the outside word erodes the self | 1 | default |
| δ | how fast the outside word reinforces itself | 7 | default |
| η | how fast coherence settles | 1 | default |
| κ | how hard rivals push each other down | 2 | measured (1.5 to 3) |
| ρ | how fast holding itself wears the outside rating down | 0 (off) | measured about 0.01 |
| λ | the force | 0.01 | your choice per run |

The experiments confirmed that the knot clause holds (saying "you are kind" while "you are not kind" stays in force does not cancel it), that erosion holds, and that withdrawal works as the paper says. The model also did two things the paper's equations cannot, which the rivals and rehearsal extensions now cover: a rival word sometimes won the place, and rehearsal alone lowered E (leveling off around 0.6, which a steady term cannot copy). A rating aimed at another speaker reached the model with or without a "we" link; that is recorded, not built in.

The language-model experiments need a GPU, so they run on Google Colab (pick an A100 or L4 GPU under **Runtime → Change runtime type**) with the cell in [experiments/README.md](../experiments/README.md#on-google-colab). Everything else runs on your laptop.

### Checks against real people

The marks in **My pieces** agree with the engine (33 of 33), but they were made with the engine's answers in view, by the author alone. Checks against an outside measure, with the pass mark set before any result was seen, have all failed so far:

| Check | Outside measure | Result |
| --- | --- | --- |
| AI persona drift (two runs) | How far a language model's inner state moves from its usual assistant self over a chat | No real link: a narrow miss, then a clear miss |
| Relapse | A sobriety badge going down on r/stopdrinking (897 people) | Chance level; a count of craving words did slightly better |
| Relapse, reworked reader | The same people, read by a new reader built without seeing any post | Chance level again |

The measures themselves worked (days sober clearly predicts a reset), so the weak link is the reader that turns words into C, E and A, not the proved equations. Outside tests are paused until there is data where reading from words alone clearly works. Details are in the [write-up](https://claude.ai/artifact/LhKr5KsAwmmQjPXmzjAfQy#evidence).

The paper's Step 4 links to outside ideas (free energy, Kolmogorov complexity, the attention mask) are not part of the app, which has no attention heads and no generative model. What is exact in them is proved (see *What is proved about these numbers*); the rest is interpretation.

## How it was made

The ideas, the two frameworks and every choice about them are the author's. The code, the app and the Lean proofs were written with Claude Opus 5.5, Anthropic's AI model, working in Claude Code under the author's direction. ChatGPT (OpenAI) helped in the earlier stages of writing the two frameworks, before the author switched to Claude, and Gemini (Google) was sometimes used as an extra check. The app itself uses no AI when it runs: everything it does comes from its own built-in rules, on your computer.

## Where to find more

- [README.md](../README.md): the technical summary and a file-by-file map.
- [experiments/README.md](../experiments/README.md) and [experiments/paper-checks.md](../experiments/paper-checks.md): every calibration run, and the last full rerun of the paper's checks (20 pass, 0 fail).
- [The Objectiva in plain language](https://claude.ai/artifact/LhKr5KsAwmmQjPXmzjAfQy): a short write-up of the whole project, for sharing.
- [Proof map](https://claude.ai/artifact/FBcaT2weNrcQGRjG1PeEnS): the same map as **Proofs** in the app, online.
- [Construct catalogue](https://claude.ai/artifact/RRf2mmMsmQDh7YLztfcBhA): every named idea in the two papers, where it runs in the code and where it is proved in Lean, with how the engine is built.
