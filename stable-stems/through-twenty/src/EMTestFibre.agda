{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTestFibre where

-- Measuring a nullhomotopy after restricting its graph to a test.
-- The input character need only vanish on the differences visible
-- as changes of representatives on the test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H)
open import EMTrackTest using (module At; module F)
import EMTrackMark as Marks
module On (k : ℕ) {X Y : Pointed₀} (r : Y →∙ X) {Z : Type}
    (h : Z → At.D.B k) where
  private module A = At k
  module D = A.D
  open D using (B; n)
  private module X₀ = D.On X using (Track; difference)
  private module Y₀ = D.On Y using (after; difference)
  open Marks.Over k X using (join; origin)
  Map = typ X → Z
  base : Map → typ X → B
  base a x = h (a x)
  End : Map → Type
  End a = X₀.Track (base a) origin
  Total = Σ[ z ∈ Z ] h z ≡ 0ₖ (suc n)
  t = fst r
  point : (a : Map) → End a → typ Y → Total
  point a p y = a (t y) , p (t y)
  Seen : (a b : Map) → End a → End b → Type
  Seen a b p q = (y : typ Y) → point a p y ≡ point b q y
  Move : Map → Map → Type
  Move a b = Σ[ m ∈ X₀.Track (base a) (base b) ]
    ((q : End b) → Seen a b (join m q) q)
  private
    abstract
      follow : {a b : Z} (p : a ≡ b) (q : h b ≡ 0ₖ (suc n)) →
        Path Total (a , cong h p ∙ q) (b , q)
      follow {a} = J (λ b p → (q : h b ≡ 0ₖ (suc n)) →
        Path Total (a , cong h p ∙ q) (b , q)) (λ q → cong (a ,_) (sym (lUnit q)))

      recover : {u v : Total} (s : u ≡ v) → snd u ≡ cong h (cong fst s) ∙ snd v
      recover {u} = J (λ v p → snd u ≡ cong h (cong fst p) ∙ snd v) (lUnit (snd u))
  abstract
    lift-move : (a b : Map) (m : X₀.Track (base a) (base b))
      (s : (y : typ Y) → a (t y) ≡ b (t y)) →
      ((y : typ Y) → m (t y) ≡ cong h (s y)) → Move a b
    lift-move a b m s e = m , λ q y →
      cong (λ j → a (t y) , j ∙ q (t y)) (e y) ∙ follow (s y) (q (t y))

  module With (χ : AbGroupHom (H X n) Scalars) where
    module R = Marks.Over.AtTest k X χ
    module S = A.On X χ
    Silent = (z : fst (H X n)) {u v : typ Y → Z} (p q : (y : typ Y) → u y ≡ v y) →
      coHomFun∙ n r z ≡ Y₀.difference (λ y → cong h (p y)) (λ y → cong h (q y)) → fst χ z ≡ false
    private
      abstract
        compare : (a : Map) (p q : End a) (s : Seen a a p q) →
          coHomFun∙ n r (X₀.difference p q) ≡
          Y₀.difference (λ y → cong h (cong fst (s y))) (λ y → refl)
        compare a p q s = sym (D.natural r (λ x → D.δ (p x) (q x)))
          ∙ cong₂ (Y₀.difference {f = λ y → h (a (t y))} {g = λ _ → 0ₖ (suc n)})
            (funExt λ y → recover (s y)) (funExt λ y → lUnit (q (t y)))
          ∙ Y₀.after (λ y → cong h (cong fst (s y))) (λ y → refl) (λ y → q (t y))
    abstract
      same : Silent → (a : Map) (m : R.Null (base a)) (p q : End a) → Seen a a p q → fst m p ≡ fst m q
      same law a m p q s = snd (snd m) p q
        ∙ cong (F._+ fst m q) (law (X₀.difference p q)
          (λ y → cong fst (s y)) (λ y → refl) (compare a p q s)) ∙ F.+IdL _
