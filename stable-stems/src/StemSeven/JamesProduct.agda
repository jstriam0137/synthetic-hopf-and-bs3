{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open PlusBis

private
  S = S₊ 4
  Words = J.James (S₊∙ 4)
  u : S → coHomK 4
  u = ∣_∣ₕ

-- Integral classes on actual reduced words.  Inserting the basepoint
-- contributes zero in both recursions.
linear : Words → coHomK 4
linear J.[] = 0ₖ 4
linear (x J.∷ xs) = u x +ₖ linear xs
linear (J.unit xs i) = lUnitₖ 4 (linear xs) (~ i)

quadratic : Words → coHomK 8
quadratic J.[] = 0ₖ 8
quadratic (x J.∷ xs) = (u x ⌣ₖ linear xs) +ₖ quadratic xs
quadratic (J.unit xs i) = (sym (lUnitₖ 8 (quadratic xs)) ∙ cong (_+ₖ quadratic xs)
  (sym (0ₖ-⌣ₖ 4 4 (linear xs)))) i

cubic : Words → coHomK 12
cubic J.[] = 0ₖ 12
cubic (x J.∷ xs) = (u x ⌣ₖ quadratic xs) +ₖ cubic xs
cubic (J.unit xs i) = (sym (lUnitₖ 12 (cubic xs)) ∙ cong (_+ₖ cubic xs)
  (sym (0ₖ-⌣ₖ 4 8 (quadratic xs)))) i

Three = S × (S × S)
word₃ : Three → Words
word₃ (x , y , z) = x J.∷ y J.∷ z J.∷ J.[]

private
  A B C : coHom 4 Three
  A = ST.∣ (λ p → u (fst p)) ∣₂
  B = ST.∣ (λ p → u (fst (snd p))) ∣₂
  C = ST.∣ (λ p → u (snd (snd p))) ∣₂

  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 8
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 4} {m = 4})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 4 4 (u (merid a j)) t)) k i

  sqA : A ⌣ A ≡ 0ₕ 8
  sqA = cong ST.∣_∣₂ (funExt λ p → sq (fst p))
  sqB : B ⌣ B ≡ 0ₕ 8
  sqB = cong ST.∣_∣₂ (funExt λ p → sq (fst (snd p)))
  sqC : C ⌣ C ≡ 0ₕ 8
  sqC = cong ST.∣_∣₂ (funExt λ p → sq (snd (snd p)))

  agree₂ : (x y : coHom 4 Three) → x ⌣ y ≡ y ⌣ x
  agree₂ x y = gradedComm'-⌣ 4 4 x y ∙ even _ ∙ transportRefl _
    where
    even : (b : coHom 8 Three) → (-ₕ'^ 4 · 4) b ≡ b
    even = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
      (funExt λ t → -ₖ'-gen-inl-left 4 4 tt (inl tt) (f t)))

  T : coHom 4 Three → coHom 4 Three → coHom 4 Three → coHom 12 Three
  T x y z = x ⌣ (y ⌣ z)
  reassoc : (x y z : coHom 4 Three) → T x y z ≡ (x ⌣ y) ⌣ z
  reassoc x y z = assoc-⌣ 4 4 4 x y z
    ∙ cong (λ p → subst (λ k → coHom k Three) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 4 4 4)) refl) ∙ transportRefl _
  swap : (x y z : coHom 4 Three) → T x y z ≡ T y x z
  swap x y z = reassoc x y z ∙ cong (_⌣ z) (agree₂ x y) ∙ sym (reassoc y x z)
  endSwap : (x y z : coHom 4 Three) → T x y z ≡ T x z y
  endSwap x y z = cong (x ⌣_) (agree₂ y z)
  repeatL : (x y : coHom 4 Three) → x ⌣ x ≡ 0ₕ 8 → T x x y ≡ 0ₕ 12
  repeatL x y q = reassoc x x y ∙ cong (_⌣ y) q ∙ 0ₕ-⌣ 8 4 y
  repeatR : (x y : coHom 4 Three) → y ⌣ y ≡ 0ₕ 8 → T x y y ≡ 0ₕ 12
  repeatR x y q = cong (x ⌣_) q ∙ ⌣-0ₕ 4 8 x

  top = T A B C
  pair-class = (A ⌣ B) +ₕ ((A ⌣ C) +ₕ (B ⌣ C))

  row : (x : coHom 4 Three) → x ⌣ pair-class ≡ T x A B +ₕ (T x A C +ₕ T x B C)
  row x = leftDistr-⌣ 4 8 x _ _ ∙ cong (T x A B +ₕ_) (leftDistr-⌣ 4 8 x _ _)

  rowA : A ⌣ pair-class ≡ top
  rowA = row A ∙ cong₂ _+ₕ_ (repeatL A B sqA) (cong (_+ₕ top) (repeatL A C sqA) ∙ lUnitₕ 12 top) ∙ lUnitₕ 12 top
  rowB : B ⌣ pair-class ≡ top
  rowB = row B ∙ cong₂ _+ₕ_ (swap B A B ∙ repeatR A B sqB)
    (cong₂ _+ₕ_ (swap B A C) (repeatL B C sqB) ∙ rUnitₕ 12 top) ∙ lUnitₕ 12 top
  rowC : C ⌣ pair-class ≡ top
  rowC = row C ∙ cong₂ _+ₕ_ (swap C A B ∙ endSwap A C B)
    (cong₂ _+ₕ_ (swap C A C ∙ repeatR A C sqC) (swap C B C ∙ repeatR B C sqC)
    ∙ rUnitₕ 12 (0ₕ 12)) ∙ rUnitₕ 12 top

  oneL : (z : S) → linear (z J.∷ J.[]) ≡ u z
  oneL z = rUnitₖ 4 _
  oneQ : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ 8
  oneQ z = rUnitₖ 8 _ ∙ ⌣ₖ-0ₖ 4 4 (u z)
  oneC : (z : S) → cubic (z J.∷ J.[]) ≡ 0ₖ 12
  oneC z = rUnitₖ 12 _ ∙ ⌣ₖ-0ₖ 4 8 (u z)
  twoQ : (y z : S) → quadratic (y J.∷ z J.∷ J.[]) ≡ u y ⌣ₖ u z
  twoQ y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneL z)) (oneQ z) ∙ rUnitₖ 8 _
  twoC : (y z : S) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 12
  twoC y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneQ z) ∙ ⌣ₖ-0ₖ 4 8 _) (oneC z) ∙ rUnitₖ 12 _

  pullL : ST.∣ (λ x → linear (word₃ x)) ∣₂ ≡ A +ₕ (B +ₕ C)
  pullL = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong (u x +ₖ_) (cong (u y +ₖ_) (oneL z)) })
  pullQ : ST.∣ (λ x → quadratic (word₃ x)) ∣₂ ≡ pair-class
  pullQ = cong ST.∣_∣₂ (funExt λ { (x , y , z) →
    cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (cong (u y +ₖ_) (oneL z)) ∙ leftDistr-⌣ₖ 4 4 (u x) (u y) (u z))
      (twoQ y z) ∙ sym (assocₖ 8 _ _ _) })
  pullC : ST.∣ (λ x → cubic (word₃ x)) ∣₂ ≡ top
  pullC = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (twoQ y z))
    (twoC y z) ∙ rUnitₖ 12 _ })

-- Pullback along the ordered three-letter word (S⁴)³ → J(S⁴).
-- This computes a cohomology coefficient on that product.
three-letter-product :
  ST.∣ (λ p → linear (word₃ p) ⌣ₖ quadratic (word₃ p)) ∣₂ ≡
  (ST.∣ (λ p → cubic (word₃ p)) ∣₂ +ₕ
   (ST.∣ (λ p → cubic (word₃ p)) ∣₂ +ₕ ST.∣ (λ p → cubic (word₃ p)) ∣₂))
three-letter-product = cong₂ _⌣_ pullL pullQ
  ∙ rightDistr-⌣ 4 8 A (B +ₕ C) pair-class
  ∙ cong (A ⌣ pair-class +ₕ_) (rightDistr-⌣ 4 8 B C pair-class)
  ∙ cong₂ _+ₕ_ rowA (cong₂ _+ₕ_ rowB rowC)
  ∙ cong (λ v → v +ₕ (v +ₕ v)) (sym pullC)

-- Read the same three-letter product in the indexed finite stage used
-- by the collapse-fibre correction.  Transporting the HIT presentation
-- inserts one transportRefl per sphere coordinate.
import Cubical.HITs.James.Inductive.Base as Fin
import Cubical.HITs.SequentialColimit as Colim
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.HITs.Sn using (sphereConnected)
import StemSeven.JamesReading as Relative
private module Read = Relative.J₂.LoopComparison 4 (sphereConnected 4) (isConnectedSubtr 2 3 (sphereConnected 4))

finite-word : Three → Relative.J₂.Stage.𝕁 3
finite-word (a , b , c) = a Fin.∷ (b Fin.∷ (c Fin.∷ Fin.[]))

as-words : Relative.J₂.Stage.𝕁 3 → Words
as-words t = fst Read.∞≃words (Colim.incl t)

three-letters-agree : (p : Three) → as-words (finite-word p) ≡ word₃ p
three-letters-agree (a , b , c) i = transportRefl a i J.∷ transportRefl b i J.∷ transportRefl c i J.∷ J.[]

finite-three-letter-product :
  ST.∣ (λ p → linear (as-words (finite-word p)) ⌣ₖ quadratic (as-words (finite-word p))) ∣₂ ≡
  (ST.∣ (λ p → cubic (as-words (finite-word p))) ∣₂ +ₕ
  (ST.∣ (λ p → cubic (as-words (finite-word p))) ∣₂ +ₕ ST.∣ (λ p → cubic (as-words (finite-word p))) ∣₂))
finite-three-letter-product = cong ST.∣_∣₂
  (funExt λ p → cong (λ w → linear w ⌣ₖ quadratic w) (three-letters-agree p)) ∙ three-letter-product
  ∙ cong (λ v → v +ₕ (v +ₕ v)) (cong ST.∣_∣₂ (funExt λ p → cong cubic (sym (three-letters-agree p))))
