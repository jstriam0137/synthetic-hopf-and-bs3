{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaRelative where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Foundations.Isomorphism using (Iso)
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import KappaAxes
open import KappaPrimarySpan using (fund; primary)
import KappaPrimarySpan as Spans
import KappaTopColumns as Columns
open import KappaFirstLayer
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import FourCell

-- Compare the two choices of lifts on the common doubled
-- attachment. Their degrees are low enough that restriction
-- determines all five coordinates.
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-map∙)
import KappaSecondLayer as Second
import DoubleRelative as Double

module At {B X : Pointed₀} (w : S₊∙ 26 →∙ B)
  (x : X →∙ K 18) (D : Second.Ladder x)
  (x₀ : PointedArrow.Cofiber w →∙ K 18)
  (a : PointedArrow.Cofiber (w ∘∙ Double.two) →∙ X)
  (agree : ST.∣ x₀ ∘∙ Double.At.a w ∣₂ ≡ ST.∣ x ∘∙ a ∣₂)
  (live : (l : Initial.Choice x₀) → ¬ (Initial.At.eval x₀ l S₁₀ ≡ 0ₕ∙ 28)) where
  module A₀ = Double.At w
  module Z = Initial x
  module Z₀ = Initial x₀
  y = x ∘∙ a
  module U = Initial y
  m : U.Z →∙ Z.Z
  m = cofiber-map∙ (fst y) (fst x) (fst a) (λ t → t) (λ _ → refl)

  module Compare (p : (v : typ A₀.W₂.Cofiber) → fst x₀ (fst A₀.a v) ≡ fst y v)
    (l : Z.Choice) (f : Z.Z →∙ KappaAxes.Y) (mark : (i : Fin 5) →
      ST.∣ KappaAxes.coordinate i ∘∙ f ∣₂ ≡ Z.At.z l i) where
    module V = A₀.Inside x₀ y p
    module C = PointedArrow V.g
    module T = Second.On.With x D l f mark
    module J = Z.At l
    private
      Target : (i : Fin 5) → H (e i) U.Z
      Target i = coHomFun∙ (e i) m (J.z i)
      Space : Fin 5 → Type₀
      Space i = Σ[ v ∈ H (e i) Z₀.Z ] coHomFun∙ (e i) V.g v ≡ Target i
      abstract
        lift-all : PT.∥ ((i : Fin 5) → Space i) ∥₁
        lift-all = finite-choice Space (λ i →
          Seq.kernel-connecting-image-restriction V.g (e i) (Target i) (gapAbove i _))
          where
          gapAbove : (i : Fin 5) → Gap C.Cofiber (suc (e i))
          gapAbove (0 , _) = V.gap 18 (7 , refl)
          gapAbove (1 , _) = V.gap 20 (5 , refl)
          gapAbove (2 , _) = V.gap 21 (4 , refl)
          gapAbove (3 , _) = V.gap 23 (2 , refl)
          gapAbove (suc (suc (suc (suc _))) , _) = V.gap 25 (0 , refl)

    module Lifted (c : (i : Fin 5) → Space i) where
      private
        read : (i : Fin 5) → coHomFun∙ (e i) Z₀.j (fst (c i)) ≡ primary i
        read i = sym (F.homotopy (e i) (V.g ∘∙ U.j) Z₀.j (λ _ → refl) (fst (c i)))
          ∙ sym (F.compose (e i) U.j V.g (fst (c i)))
          ∙ cong (coHomFun∙ (e i) U.j) (snd (c i))
          ∙ F.compose (e i) U.j m (J.z i)
          ∙ F.homotopy (e i) (m ∘∙ U.j) Z.j (λ _ → refl) (J.z i) ∙ J.reads i
      l₀ : Z₀.Choice
      l₀ i = fst (c i) , read i
      module J₀ = Z₀.At l₀

      module LiftMap (f₀ : Z₀.Z →∙ KappaAxes.Y) (mark₀ : (i : Fin 5) →
        ST.∣ KappaAxes.coordinate i ∘∙ f₀ ∣₂ ≡ J₀.z i) where
        private
          MapPath : Fin 5 → Type₀
          MapPath i = (KappaAxes.coordinate i ∘∙ f₀) ∘∙ V.g ≡ (KappaAxes.coordinate i ∘∙ f) ∘∙ m
          abstract
            paths : PT.∥ ((i : Fin 5) → MapPath i) ∥₁
            paths = finite-choice MapPath (λ i → Iso.fun ST.PathIdTrunc₀Iso
              (cong (coHomFun∙ (e i) V.g) (mark₀ i) ∙ snd (c i)
              ∙ cong (coHomFun∙ (e i) m) (sym (mark i))))

        module Fill (h : T.Choices) (q : (i : Fin 5) → MapPath i) where
          module R₀ = T.At h
          module Map = Square.At V.g f m f₀ (λ v → funExt λ i → cong (λ z → fst z v) (q i))
          seed : R.Generators (CohomologySquares C.Cofiber)
          seed i = coHomFun∙ (r i) Map.map (R₀.y i)
          private
            module F₂₈ = F 28
            t = R₀.y (6 , tt)
            abstract
              restriction : coHomFun∙ 28 C.quotient (seed (6 , tt)) ≡ J₀.eval S₁₀
              restriction = F₂₈.compose C.quotient Map.map t
                ∙ F₂₈.homotopy (Map.map ∘∙ C.quotient) (T.C.quotient ∘∙ f₀) (λ _ → refl) t
                ∙ sym (F₂₈.compose f₀ T.C.quotient t)
                ∙ cong (coHomFun∙ 28 f₀) (snd (h (6 , tt)))
                ∙ E.map-evaluation (pullback f₀) T.coords S₁₀
                ∙ E.generators-evaluation (CohomologySquares Z₀.Z) _ J₀.z mark₀ S₁₀

              erase : SqRed⁺ 28 1 (seed (6 , tt)) ≡ 0ₕ∙ 29
              erase = sym (A.+IdR C.Cofiber 29 _)
                ∙ cong (A._+_ C.Cofiber 29 (SqRed⁺ 28 1 (seed (6 , tt))))
                  (sym (plus-zero (after 27 2 (after 26 1 (V.gap 24 (1 , refl) (seed (4 , tt)))))
                    (plus-zero (after 25 4 (V.gap 23 (2 , refl) (seed (3 , tt))))
                      (plus-zero (after 23 6 (V.gap 21 (4 , refl) (seed (2 , tt))))
                        (after 22 7 (V.gap 20 (5 , refl) (seed (1 , tt))))))))
                ∙ sym (R.map-evaluation (pullback Map.map) R₀.y T₁₁)
                ∙ cong (coHomFun∙ 29 Map.map) R₀.vanishes ∙ pres1 (snd (coHomHom∙ 29 Map.map))
          abstract
            contradiction : ⊥
            contradiction = live l₀ (sym restriction ∙ cong (coHomFun∙ 28 C.quotient)
              (V.detects _ erase) ∙ pres1 (snd (coHomHom∙ 28 C.quotient)))

        abstract
          impossible : ⊥
          impossible = PT.rec2 isProp⊥ Fill.contradiction T.lifts paths

      abstract
        impossible : ⊥
        impossible = PT.rec isProp⊥ (λ { (f₀ , z) → LiftMap.impossible f₀ z }) J₀.represents

    abstract
      impossible : ⊥
      impossible = PT.rec isProp⊥ Lifted.impossible lift-all

  abstract
    impossible : ⊥
    impossible = PT.rec2 isProp⊥ (λ q l → PT.rec isProp⊥
      (λ { (f , z) → Compare.impossible (funExt⁻ (cong fst q)) l f z }) (Z.At.represents l))
      (Iso.fun ST.PathIdTrunc₀Iso agree) (Z.exists (Second.Ladder.early D))
