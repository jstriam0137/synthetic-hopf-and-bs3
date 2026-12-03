{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveCartanExpressions where

open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom; coHomGr; 0ₕ; _+ₕ_)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)
import HopfInvariantOne.Algebra.SteenrodMilnorLabeledCartan as Labeled
import HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers as Powers
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP

data Expr (L : Type₀) : ℕ → Type₀ where
  power : (l : L) (n : ℕ) (coefficient : Bool) → Expr L n
  nul : ∀ n → Expr L n
  plus : ∀ {n} → Expr L n → Expr L n → Expr L n
  cup : ∀ {n m} → Expr L n → Expr L m → Expr L (n + m)
  cast : ∀ {n m} → n ≡ m → Expr L n → Expr L m

private
  sum : ∀ {L n} (k : ℕ) → (ℕ → Expr L n) → Expr L n
  sum {n = n} zero f = nul n
  sum (suc k) f = plus (f k) (sum k f)
  guard : ∀ {L n} (j i : ℕ) → (j ≤ i → Expr L n) → Expr L n
  guard {n = n} j i inside with ≤Dec j i
  ... | yes p = inside p
  ... | no _ = nul n
  guarded : ∀ {L n} (j i : ℕ) (inside : j ≤ i → Expr L n) (p : j ≤ i) → guard j i inside ≡ inside p
  guarded j i inside p with ≤Dec j i
  ... | yes q = cong inside (isProp≤ q p)
  ... | no bad = Empty.rec (bad p)

-- This syntax contains only labelled projective powers, cups, sums and
-- degree transports. The square function eliminates all operation nodes.
square : ∀ {L n} (i : ℕ) → Expr L n → Expr L (n + i)
square i (power l n b) = power l (n + i) (b and choose₂ n i)
square i (nul n) = nul (n + i)
square i (plus f g) = plus (square i f) (square i g)
square i (cup {n = n} {m} f g) = sum (suc i) λ j → guard j i λ p →
  cast (cartan-summand-degree n m i j p) (cup (square (i ∸ j) f) (square j g))
square i (cast p f) = cast (cong (_+ i) p) (square i f)

output : ℕ → List ℕ → ℕ
output n [] = n
output n (i ∷ is) = output (n + i) is
expand : ∀ {L n} (is : List ℕ) → Expr L n → Expr L (output n is)
expand [] f = f
expand (i ∷ is) f = expand is (square i f)

module At (X L : Type₀) (label : L → X → RP.X) where
  private module P = Labeled.At X using (pull; module C)
  module C = P.C using (H; sumH; cupH⁺; SqH⁺; SqH⁺-additive; SqH⁺-hom; SqH⁺-Cartan; cartan-class-term; cartan-class-term-below)
  realize : ∀ {n} → Expr L n → C.H n
  realize (power l n b) = P.pull (label l) n b
  realize (nul n) = 0ₕ n
  realize (plus f g) = realize f +ₕ realize g
  realize (cup {n = n} {m} f g) = C.cupH⁺ n m (realize f) (realize g)
  realize (cast p f) = subst C.H p (realize f)

  private
    on-power : (l : L) (n i : ℕ) (b : Bool) → C.SqH⁺ n i (realize (power l n b))
      ≡ realize (square i (power l n b))
    on-power l n i false = cong (C.SqH⁺ n i) (IsGroupHom.pres1 (coHomHom {G = ℤ/2} n (label l) .snd))
      ∙ IsGroupHom.pres1 (C.SqH⁺-hom n i .snd) ∙ sym (IsGroupHom.pres1 (coHomHom {G = ℤ/2} (n + i) (label l) .snd))
    on-power l n i true = natural (RP.gen n) ∙ cong (coHomHom {G = ℤ/2} (n + i) (label l) .fst) (Powers.square-on-power n i)
      where
      natural : (u : RP.C.H n) → C.SqH⁺ n i (coHomHom {G = ℤ/2} n (label l) .fst u)
        ≡ coHomHom {G = ℤ/2} (n + i) (label l) .fst (RP.C.SqH⁺ n i u)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
    sum-path : ∀ d k f (g : ℕ → Expr L d) → (∀ j → j < k → f j ≡ realize (g j))
      → C.sumH d k f ≡ realize (sum k g)
    sum-path d zero f g h = refl
    sum-path d (suc k) f g h = cong₂ _+ₕ_ (h k ≤-refl) (sum-path d k f g (λ j le → h j (<≤-trans le ≤-sucℕ)))
    square-cast : ∀ {n m} (p : n ≡ m) i (v : C.H n) → C.SqH⁺ m i (subst C.H p v)
      ≡ subst C.H (cong (_+ i) p) (C.SqH⁺ n i v)
    square-cast {n} p i v = J (λ m p → C.SqH⁺ m i (subst C.H p v)
      ≡ subst C.H (cong (_+ i) p) (C.SqH⁺ n i v))
      (cong (C.SqH⁺ n i) (transportRefl v) ∙ sym (transportRefl _)) p

  actual : ∀ {n} (i : ℕ) (f : Expr L n) → C.SqH⁺ n i (realize f) ≡ realize (square i f)
  actual i (power l n b) = on-power l n i b
  actual i (nul n) = IsGroupHom.pres1 (C.SqH⁺-hom n i .snd)
  actual i (plus f g) = C.SqH⁺-additive _ i (realize f) (realize g) ∙ cong₂ _+ₕ_ (actual i f) (actual i g)
  actual i (cup {n = n} {m} f g) = C.SqH⁺-Cartan n m i (realize f) (realize g)
    ∙ sum-path ((n + m) + i) (suc i) (C.cartan-class-term n m i (realize f) (realize g)) (λ j → guard j i (term j)) (λ j smaller → each j (pred-≤-pred smaller))
    where
    term : ∀ j → j ≤ i → Expr L ((n + m) + i)
    term = λ j p → cast (cartan-summand-degree n m i j p) (cup (square (i ∸ j) f) (square j g))
    each : ∀ j (p : j ≤ i) → C.cartan-class-term n m i (realize f) (realize g) j ≡ realize (guard j i (term j))
    each j p = C.cartan-class-term-below n m i (realize f) (realize g) j p
      ∙ cong (subst C.H (cartan-summand-degree n m i j p))
        (cong₂ (C.cupH⁺ (n + (i ∸ j)) (m + j)) (actual (i ∸ j) f) (actual j g))
      ∙ sym (cong realize (guarded j i (term j) p))
  actual i (cast p f) = square-cast p i (realize f) ∙ cong (subst C.H (cong (_+ i) p)) (actual i f)

  apply : ∀ n (is : List ℕ) → C.H n → C.H (output n is)
  apply n [] v = v
  apply n (i ∷ is) v = apply (n + i) is (C.SqH⁺ n i v)
  word : ∀ {n} (is : List ℕ) (f : Expr L n) → apply n is (realize f) ≡ realize (expand is f)
  word [] f = refl
  word (i ∷ is) f = cong (apply _ is) (actual i f) ∙ word is (square i f)
