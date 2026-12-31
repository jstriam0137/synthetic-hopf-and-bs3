{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSeventhDescent where

-- For π₂₅(S⁷) a single additional element, together with the
-- double suspensions, tests divisibility by three under any
-- homomorphism to an abelian group. Twelve times the additional
-- element is itself a double suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import MarkedSeventh using (seventh-stem)
open import SixthStageBottom using (Z; E)
open import SixthStageGenerator using (module At; module R; Axis; Marked; Primitive; δ; G; E²; K)
open import EighteenSeventhAxes using (lower-six; bottom; axis)
import EighteenSeventhImage

module A = At (seventh-stem 7) lower-six bottom
open A public using (σ; α; indivisible; lifts)
Mark : Type₀
Mark = Σ[ v ∈ Axis ] Marked v × (Σ[ x ∈ fst Z ] fst δ x ≡ fst (π'∘∙Hom 22 v) α)

value : Mark → fst G
value (_ , _ , x , _) = fst R.realize x

abstract
  twelve : (m : Mark) → isInIm E² (pos 12 ℤ[ G ]· value m)
  twelve (v , t , x , e) = T.map (λ { (w , u) → w , sym (R.realize-bottom (fst E w))
    ∙ cong (fst R.realize) u ∙ homPresℤ· R.realize x (pos 12) }) (A.triple v x e)

  marks : T.∥ Mark ∥₁
  marks = T.rec T.squash₁ (λ { (v , t) → T.map (λ w → v , t , w) (lifts v σ) }) axis

module To {U : Group₀} (c : Comm U) (r : GroupHom G U) where
  open A.To c r public using (First; module D; module C; f; q)
  open EighteenSeventhImage.To c r public using (Test)
  private module T₀ = EighteenSeventhImage.To c r

  abstract
    detect : First → (v : Axis) → Marked v → (w : fst K) → Primitive w →
      (x : fst Z) → fst δ x ≡ fst (π'∘∙Hom 22 v) w → D.Has (fst f x) → Test
    detect first v cov w prim x e a =
      T₀.divide (A.To.By.detect c r first v cov w prim x e a)

    divide : First → (m : Mark) → D.Has (fst r (value m)) → Test
    divide h (v , t , x , e) = detect h v t α indivisible x e
