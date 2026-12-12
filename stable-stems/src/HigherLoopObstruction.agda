{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module HigherLoopObstruction where

-- CP⁵ cannot map to Ω⁷S⁹ with bottom map a multiple of the
-- iterated suspension unit of degree prime to five.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; _·_; ·-comm; snotz)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω; Ω→)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Data.Nat using (suc)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.ProjectiveExtension using (module CP; L; obs; basis; power; line)
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.ProjectiveFour using (bottom; Result)
open import StemSeven.ProjectiveAddition using (scale)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.FifthWitness as Fifth
open import HigherLoopTarget using (W)
open import HigherLoopSuspension using (j; times; j-power; stabilize; raise; j-eq; Target)
open import HigherLoopComparison using (compare; incl)

unit : S₊ 2 → typ ((Ω^ 7) (S₊∙ 9))
unit = fst (raise 7 (S₊∙ 2))

Bottom : ℕ → (CP.HP 5 → W) → Type₀
Bottom n g = (x : CP.HP 1) → g (incl x) ≡ times n (unit (fst line x))

private
  S = π'Gr 9 (S₊∙ 3)

  lift-unit : (k : ℕ) (u : L → typ (Ω (Target k (S₊∙ 3)))) →
    ((x : L) → u x ≡ fst (Ω→ (raise k (S₊∙ 3))) x) →
    (x : CP.HP 1) → u (basis x) ≡ fst (raise (suc k) (S₊∙ 2)) (fst line x)
  lift-unit k u h x = h (basis x)

  abstract
    j-unit : (x : CP.HP 1) → j (basis x) ≡ unit (fst line x)
    j-unit = lift-unit 6 j j-eq

  commute : (m n : ℕ) (u : L) → power n (power m u) ≡ power m (power n u)
  commute m n u = power-times n m u ∙ cong (λ k → power k u) (·-comm n m)
    ∙ sym (power-times m n u)

Kernel : Type₀
Kernel = (z : fst S) → stabilize z ≡ 1π' 16 → pos 8 ℤ[ S ]· z ≡ 1π' 10

module On (e₄ : isContr (π' 11 (S₊∙ 7))) (eta : EtaOnto) (kernel : Kernel) where
  private
    abstract
      killed : (f : CP.HP 4 → L) (g : CP.HP 5 → W) →
        ((x : CP.HP 1) → j (f (bottom x)) ≡ g (incl x)) →
        pos 32 ℤ[ S ]· obs 4 f ≡ 1π' 10
      killed f g h = multiply S (obs 4 f) 8 4 ∙ cong (pos 8 ℤ[ S ]·_) (sym (scale 4 4 f))
        ∙ kernel _ (compare e₄ f g h)

      contradict : (m n : ℕ) → ¬ m mod 5 ≡ 0 → ¬ n mod 5 ≡ 0 →
        (f : CP.HP 4 → L) → ((x : CP.HP 1) → f (bottom x) ≡ power m (basis x)) →
        (g : CP.HP 5 → W) → Bottom n g → ⊥
      contradict m n mz nz f eq g h = snotz (Fifth.obstruction n m 32 nz mz
        (power n ∘ f) (λ x → cong (power n) (eq x))
        (killed (power n ∘ f) (times m ∘ g) agree))
        where
        agree : (x : CP.HP 1) → j (power n (f (bottom x))) ≡ times m (g (incl x))
        agree x = cong j (cong (power n) (eq x) ∙ commute m n (basis x))
          ∙ j-power m (power n (basis x))
          ∙ cong (times m) (j-power n (basis x) ∙ cong (times n) (j-unit x) ∙ sym (h x))

  abstract
    no-extension : (n : ℕ) → ¬ n mod 5 ≡ 0 → (g : CP.HP 5 → W) → ¬ Bottom n g
    no-extension n nz g h = T.rec isProp⊥ (λ v → impossible v) (Fifth.On.build eta)
      where
      impossible : Result → ⊥
      impossible (f , eq) = contradict (56 · 24) n snotz nz f
        (λ x → eq x ∙ power-times 56 24 (basis x)) g h
