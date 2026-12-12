{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Divisibility where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_; _≡ᵇ_)
open import Cubical.Data.Nat.Properties using (≡→≡ᵇ; snotz; ·-comm; ·-assoc; +-zero)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id; zero-charac-gen)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; false; not)
open import Cubical.Data.Fin.Base using (Fin; finj; toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.Residues using (each; reduce)
import StemSeven.Cyclic240 as C

private
  -- None of 1,...,239 have zero residue simultaneously at 16, 3 and 5.
  total : ℕ → ℕ
  total m = (m mod 16) + ((m mod 3) + (m mod 5))

  valid : ℕ → Bool
  valid i = not (total (suc i) ≡ᵇ 0)

  contradict : (b : Bool) → Bool→Type (not b) → Bool→Type b → Empty.⊥
  contradict false _ p = p

  abstract
    separate : (i : Fin 239) → total (suc (fst i)) ≡ 0 → Empty.⊥
    separate i p = contradict (total (suc (fst i)) ≡ᵇ 0)
      (each 239 valid tt i) (≡→≡ᵇ p)

module On (G : Group₀) (x : fst G) where
  private module G = GroupStr (snd G)
  multiple : ℕ → fst G
  multiple n = pos n ℤ[ G ]· x

  Detects : ℕ → Type₀
  Detects d = (n : ℕ) → multiple n ≡ G.1g → n mod d ≡ 0

  Apart : ℕ → Type₀
  Apart n = (i : Fin n) → multiple (suc (fst i)) ≡ G.1g → Empty.⊥

  distinct : (n : ℕ) → Apart n → (i j : Fin (suc n))
    → multiple (fst i) ≡ multiple (fst j) → fst i ≡ fst j
  distinct n h (0 , _) (0 , _) p = refl
  distinct n h (0 , _) (suc j , r) p = Empty.rec (h (j , r) (sym p))
  distinct n h (suc i , q) (0 , _) p = Empty.rec (h (i , q) p)
  distinct (suc n) h (suc i , q) (suc j , r) p =
    cong suc (distinct n (λ k → h (finj {k = n} k))
      (i , q) (j , r) (GroupTheory.·CancelL G x p))

  module Short (h : Apart 239) (bound : Bound 240 (fst G)) where
    module F = C.Distinct.From G x 239 bound
      (λ {i j} p → toℕ-injective {k = 240} (distinct 239 h i j p))
    open F public using (period; equivalence; exhausts)

    at-one : fst (fst equivalence) (1 , tt) ≡ x
    at-one = G.·IdR x

  -- A detector of denominator 240 suffices. The period is a conclusion.
  module From (detect : Detects 240) (bound : Bound 240 (fst G)) where
    apart : Apart 239
    apart (i , p) h = snotz
      (sym (<→mod≡id (suc i) 240 (<ᵗ→< {n = suc i} {m = 240} p))
        ∙ detect (suc i) h)
    open Short apart bound public

  -- The three detectors may also be proved independently.
  module Local (at16 : Detects 16) (at3 : Detects 3) (at5 : Detects 5)
               (bound : Bound 240 (fst G)) where
    apart : Apart 239
    apart i h = separate i
      (cong₂ _+_ (at16 (suc (fst i)) h) (cong₂ _+_ (at3 (suc (fst i)) h) (at5 (suc (fst i)) h)))
    open Short apart bound public

-- It suffices to detect one (possibly different) class at each prime via
-- characters. The CRT coefficients select each component independently.
-- No commutativity or global exponent assumption on G is needed here.
module Characters (G : Group₀)
  (χ₂ : GroupHom G (ℤGroup/ 16)) (χ₃ : GroupHom G (ℤGroup/ 3))
  (χ₅ : GroupHom G (ℤGroup/ 5))
  (x y z : fst G)
  (at₂ : fst χ₂ x ≡ (1 , tt)) (at₃ : fst χ₃ y ≡ (1 , tt)) (at₅ : fst χ₅ z ≡ (1 , tt))
  (bound : Bound 240 (fst G)) where

  private
    module G = GroupStr (snd G)
    a = pos 225 ℤ[ G ]· x
    b = pos 160 ℤ[ G ]· y
    c = pos 96 ℤ[ G ]· z

  generator = a G.· b G.· c

  private
    module Read (n : ℕ) (χ : GroupHom G (ℤGroup/ suc (suc n))) where
      d = suc (suc n)
      module T = GroupStr (snd (ℤGroup/ d))
      power : (m : ℕ) (u : fst G) → fst (fst χ (pos m ℤ[ G ]· u)) ≡ (m · fst (fst χ u)) mod d
      power m u = cong fst (homPresℤ· χ u (pos m)) ∙ reduce (suc n) (fst χ u) m

      one : (m : ℕ) (u : fst G) → fst χ u ≡ (1 , tt)
          → fst (fst χ (pos m ℤ[ G ]· u)) ≡ m mod d
      one m u p = power m u ∙ cong (_mod d)
        (cong (m ·_) (cong fst p) ∙ ·-comm m 1 ∙ +-zero m)

      hit : (m : ℕ) (u : fst G) → fst χ u ≡ (1 , tt) → m mod d ≡ 1
          → fst χ (pos m ℤ[ G ]· u) ≡ (1 , tt)
      hit m u p e = toℕ-injective {k = d} (one m u p ∙ e)

      kill : (k : ℕ) (u : fst G) → fst χ (pos (k · d) ℤ[ G ]· u) ≡ (0 , tt)
      kill k u = toℕ-injective {k = d}
        (power (k · d) u ∙ cong (_mod d)
          (sym (·-assoc k d r) ∙ cong (k ·_) (·-comm d r) ∙ ·-assoc k r d)
          ∙ zero-charac-gen d (k · r))
        where r = fst (fst χ u)

      combine : {i j k : Fin d} → fst χ a ≡ i → fst χ b ≡ j → fst χ c ≡ k
        → fst χ generator ≡ i T.· j T.· k
      combine p q r = IsGroupHom.pres· (snd χ) a (b G.· c)
        ∙ cong₂ T._·_ p (IsGroupHom.pres· (snd χ) b c ∙ cong₂ T._·_ q r)

      detects : fst χ generator ≡ (1 , tt) → On.Detects G generator d
      detects p m h = sym (one m generator p)
        ∙ cong fst (cong (fst χ) h ∙ IsGroupHom.pres1 (snd χ))

    module Two = Read 14 χ₂
    module Three = Read 1 χ₃
    module Five = Read 3 χ₅

  read₂ : fst χ₂ generator ≡ (1 , tt)
  read₂ = Two.combine (Two.hit 225 x at₂ refl) (Two.kill 10 y) (Two.kill 6 z)

  read₃ : fst χ₃ generator ≡ (1 , tt)
  read₃ = Three.combine (Three.kill 75 x) (Three.hit 160 y at₃ refl) (Three.kill 32 z)

  read₅ : fst χ₅ generator ≡ (1 , tt)
  read₅ = Five.combine (Five.kill 45 x) (Five.kill 32 y) (Five.hit 96 z at₅ refl)

  open On.Local G generator (Two.detects read₂) (Three.detects read₃)
    (Five.detects read₅) bound public
