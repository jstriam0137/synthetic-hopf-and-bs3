{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SteenrodMilnorLabeledCartan where

-- Each label can be any map to RP∞. In particular take the projections
-- from a finite product. The actual Cartan expansion uses the binomial
-- coefficient of each label separately, including repeated exponents.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base using (module AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun; coHomGr; 0ₕ)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as S
open import HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers using (square-on-power)

private
  guard : ∀ {ℓ} {Y : Type ℓ} (j i : ℕ) (zero : Y) (inside : j ≤ i → Y) → Y
  guard j i z inside with ≤Dec j i
  ... | yes p = inside p
  ... | no _ = z
  below : ∀ {ℓ} {Y : Type ℓ} (j i : ℕ) (zero : Y) (inside : j ≤ i → Y) (p : j ≤ i)
    → guard j i zero inside ≡ inside p
  below j i z inside p with ≤Dec j i
  ... | yes q = cong inside (isProp≤ q p)
  ... | no empty = Empty.rec (empty p)

module At {ℓ} (X : Type ℓ) where
  module C = Cartan.Construction X
  Label = X → S.X
  Powers = List (ℕ × Label)
  degree : Powers → ℕ
  degree [] = 0
  degree ((n , f) ∷ v) = n + degree v
  pull : Label → (n : ℕ) → Bool → C.H n
  pull f n b = coHomFun n f (S.bit n b)
  private constant : Label
  constant _ = 0ₖ {G = ℤ/2} 1
  monomial : (v : Powers) → C.H (degree v)
  monomial [] = pull constant 0 true
  monomial ((n , f) ∷ v) = C.cupH⁺ n (degree v) (pull f n true) (monomial v)

  private
    natural : (f : Label) (m i : ℕ) (x : S.C.H m)
      → C.SqH⁺ m i (coHomFun m f x) ≡ coHomFun (m + i) f (S.C.SqH⁺ m i x)
    natural f m i = ST.elim (λ _ → ST.isSetPathImplicit) λ u → refl
    single : (f : Label) (m i : ℕ) → C.SqH⁺ m i (pull f m true) ≡ pull f (m + i) (choose₂ m i)
    single f m i = natural f m i (S.gen m) ∙ cong (coHomFun (m + i) f) (square-on-power m i)

  term : (f : Label) (n m i j : ℕ) (rest : C.H (m + j)) → j ≤ i → C.H ((n + m) + i)
  term f n m i j rest p = subst C.H (cartan-summand-degree n m i j p)
    (C.cupH⁺ (n + (i ∸ j)) (m + j) (pull f (n + (i ∸ j)) (choose₂ n (i ∸ j))) rest)

  expansion : (v : Powers) (i : ℕ) → C.H (degree v + i)
  expansion [] i = pull constant i (choose₂ 0 i)
  expansion ((n , f) ∷ v) i = C.sumH ((n + degree v) + i) (suc i) (λ j →
    guard j i (0ₕ ((n + degree v) + i)) (term f n (degree v) i j (expansion v j)))

  private
    agree : (d c : ℕ) (f g : ℕ → C.H d) → ((j : ℕ) → j < c → f j ≡ g j) → C.sumH d c f ≡ C.sumH d c g
    agree d zero f g e = refl
    agree d (suc c) f g e = cong₂ (AbGroupStr._+_ (coHomGr d ℤ/2 X .snd)) (e c ≤-refl)
      (agree d c f g (λ j less → e j (<≤-trans less ≤-sucℕ)))

  labeled-Cartan : (v : Powers) (i : ℕ) → C.SqH⁺ (degree v) i (monomial v) ≡ expansion v i
  labeled-Cartan [] i = single constant 0 i
  labeled-Cartan ((n , f) ∷ v) i = C.SqH⁺-Cartan n m i (pull f n true) (monomial v)
    ∙ agree ((n + m) + i) (suc i) _ _ (λ j h → each j (pred-≤-pred h))
    where
    m = degree v
    each : (j : ℕ) (p : j ≤ i) → C.cartan-class-term n m i (pull f n true) (monomial v) j
      ≡ guard j i (0ₕ ((n + m) + i)) (term f n m i j (expansion v j))
    each j p = C.cartan-class-term-below n m i (pull f n true) (monomial v) j p
      ∙ cong (subst C.H (cartan-summand-degree n m i j p))
         (cong₂ (C.cupH⁺ (n + (i ∸ j)) (m + j)) (single f n (i ∸ j)) (labeled-Cartan v j))
      ∙ sym (below j i (0ₕ ((n + m) + i)) (term f n m i j (expansion v j)) p)
