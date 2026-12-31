{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeTestNormalized where

-- On normalized pairs the calibration descends to the graph on
-- the smaller test. Measurements use only the last two variables.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)

private module EMTestDescent where
  -- Extend a mark from normalized maps. To recognize the mark on a
  -- different map it suffices to compare the two graphs on the test.
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import EMTrackTest using (module At; module F)
  import EMTrackMark as Marks
  import EMTrackPrepend
  import EMTestFibre

  module On (k : ℕ) {X Y : Pointed₀} (r : Y →∙ X) {Z : Type}
      (h : Z → At.D.B k) (χ : AbGroupHom (H X (suc k)) Scalars) where
    module A = EMTestFibre.On k r h using (module With; End; Map; Move; Seen; base; t)
    open A using (Map; End; Move; Seen; base; t)
    open A.With χ using (Silent; same; module R)
    open Marks.Over k X using (join; origin)
    open EMTrackPrepend.On k X χ using (prepend)
    module Given (silent : Silent) (P : Map → Type) (prop : (u : Map) → isProp (P u))
        (normalize : (a b : Map) → P a → P b →
          ((y : typ Y) → a (t y) ≡ b (t y)) → T.∥ a ≡ b ∥₁)
        (mark : (a : Map) → P a → R.Null (base a)) where
      private
        abstract
          agree : (a b : Map) (x : P a) (y : P b) (p : End a) (q : End b) →
            Seen a b p q → fst (mark a x) p ≡ fst (mark b y) q
          agree a b x y p q e = T.rec (F.is-set _ _) (λ j → step b j y q e)
            (normalize a b x y (λ u → cong fst (e u)))
            where
            step : (c : Map) → a ≡ c → (z : P c) (m : End c) → Seen a c p m →
              fst (mark a x) p ≡ fst (mark c z) m
            step c = J (λ d _ → (z : P d) (m : End d) → Seen a d p m →
              fst (mark a x) p ≡ fst (mark d z) m)
              (λ z m s → same silent a (mark a x) p m s ∙ cong (λ j → fst (mark a j) m) (prop a x z))
              {y = c}

      Choice : Map → Type
      Choice a = Σ[ v ∈ Map ] P v × Move v a
      at : (a : Map) → Choice a → R.Null (base a)
      at a (v , x , j , _) = prepend j (mark v x)

      abstract
        compatible : (a b : Map) (p : End a) (q : End b) → Seen a b p q →
          (u : Choice a) (v : Choice b) → fst (at a u) p ≡ fst (at b v) q
        compatible a b p q s (v , x , j , f) (w , y , l , g) =
          agree v w x y (join j p) (join l q) (λ t → f p t ∙ s t ∙ sym (g q t))

        unique : (a : Map) (u v : Choice a) → at a u ≡ at a v
        unique a u v = Σ≡Prop (λ _ → isProp× T.squash₁ (isPropΠ2 λ _ _ → F.is-set _ _))
          (funExt λ p → compatible a a p p (λ _ → refl) u v)

      select : (a : Map) → T.∥ Choice a ∥₁ → R.Null (base a)
      select a = T.rec→Set (R.level (base a) origin) (at a) (unique a)
      abstract
        compare : (a b : Map) (e : T.∥ Choice a ∥₁) (f : T.∥ Choice b ∥₁)
          (p : End a) (q : End b) → Seen a b p q → fst (select a e) p ≡ fst (select b f) q
        compare a b e f p q h = T.rec (F.is-set _ _) (λ u → T.rec (F.is-set _ _) (λ v →
          cong (λ z → fst (select a z) p) (T.squash₁ e T.∣ u ∣₁)
          ∙ compatible a b p q h u v ∙ cong (λ z → fst (select b z) q) (T.squash₁ T.∣ v ∣₁ f)) f) e

private module R43RestrictedDifferential where
  -- The character of a difference of tracks is still zero when
  -- its origin as a change of representatives is seen only on a test.
  open import Cubical.Foundations.GroupoidLaws using (cong-∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
  open import TwentyRelativeDomain using (add)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import ProbeRotationColumns using (M)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
  open import SqFreeLoops using (module L) renaming (module At to Sq)
  import EMTrackTest

  module E = EMTrackTest.At 58 using (module D)

  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Data.Sigma using (Σ-syntax)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙; coHomHom∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-natural)
  import R43FreeLoop
  open R43FreeLoop.Differential using (linear; R; a; b; f)
  import AdamsTerms
  open IsGroupHom

  row : {D : Pointed₀} → fst (H D 52) → fst (H D 53) → fst (H D 59)
  row x y = SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
    (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x)

  module Along {W D : Pointed₀} (r : D →∙ W) (χ : AbGroupHom (H W 59) Scalars)
      (ker : (z : fst (H W 59)) → coHomFun∙ 59 r z ≡ 0ₕ∙ 59 → fst χ z ≡ false)
      (kills : (x : fst (H W 52)) (y : fst (H W 53)) → fst χ (row {W} x y) ≡ false)
      (first : isSurjective (coHomHom∙ {G = ℤ/2} 52 r))
      (second : (y : fst (H D 53)) →
        T.∥ Σ[ v ∈ fst (H W 53) ] SqRed⁺ 53 1 y ≡ coHomFun∙ 54 r (SqRed⁺ 53 1 v) ∥₁) where
    private
      module V = AbGroupStr (snd (H D 59))
      module S = E.D.On W
      abstract
        same : (z t : fst (H W 59)) → fst χ t ≡ false → coHomFun∙ 59 r z ≡ coHomFun∙ 59 r t →
          fst χ z ≡ false
        same z t e h = sym (EMTrackTest.F.+IdR _) ∙ cong (fst χ z EMTrackTest.F.+_) (sym e) ∙ sym (pres· (snd χ) z t)
          ∙ ker _ (pres· (snd (coHomHom∙ 59 r)) z t
            ∙ cong (V._+ coHomFun∙ 59 r t) h ∙ AdamsTerms.At.red-two D 59 _)

        transfer : (x : fst (H D 52)) (y : fst (H D 53))
          (u : fst (H W 52)) → coHomFun∙ 52 r u ≡ x →
          (v : fst (H W 53)) → SqRed⁺ 53 1 y ≡ coHomFun∙ 54 r (SqRed⁺ 53 1 v) →
          coHomFun∙ 59 r (row {W} u v) ≡ row {D} x y
        transfer x y u e v h = pres· (snd (coHomHom∙ 59 r)) _ _ ∙ cong₂ V._+_
          (SqRed⁺-natural 55 4 r (SqRed⁺ 53 2 (SqRed⁺ 52 1 u)) ∙ cong (SqRed⁺ 55 4)
            (SqRed⁺-natural 53 2 r (SqRed⁺ 52 1 u) ∙ cong (SqRed⁺ 53 2)
              (SqRed⁺-natural 52 1 r u ∙ cong (SqRed⁺ 52 1) e)))
          (pres· (snd (coHomHom∙ 59 r)) _ _ ∙ cong₂ V._+_
            (SqRed⁺-natural 54 5 r (SqRed⁺ 53 1 v) ∙ cong (SqRed⁺ 54 5) (sym h))
            (SqRed⁺-natural 52 7 r u ∙ cong (SqRed⁺ 52 7) e))
        evaluated : (z : fst (H W 59)) (x : D →∙ K 52) (y : D →∙ K 53) →
          coHomFun∙ 59 r z ≡ E.D.class D (λ w → R (fst x w) (fst y w)) → fst χ z ≡ false
        evaluated z x y e = T.rec (EMTrackTest.F.is-set (fst χ z) false) (λ { (u , l) →
          T.rec (EMTrackTest.F.is-set (fst χ z) false) (λ { (v , h) → same z (row {W} u v) (kills u v)
            (e ∙ E.D.pointed D t ∙ sym (transfer ∣ x ∣₂ ∣ y ∣₂ u l v h)) }) (second ∣ y ∣₂) })
          (first ∣ x ∣₂)
          where
          t : D →∙ K 59
          t = add 59 (Sq⁺∙ 55 4 ∘∙ (Sq⁺∙ 53 2 ∘∙ (Sq⁺∙ 52 1 ∘∙ x)))
                (add 59 (Sq⁺∙ 54 5 ∘∙ (Sq⁺∙ 53 1 ∘∙ y)) (Sq⁺∙ 52 7 ∘∙ x))
        zero : (z : fst (H W 59)) (x : typ D → typ (K 52)) (y : typ D → typ (K 53)) →
          coHomFun∙ 59 r z ≡ E.D.class D (λ w → R (x w) (y w)) → fst χ z ≡ false
        zero z x y h = T.rec (EMTrackTest.F.is-set (fst χ z) false) (λ s →
          T.rec (EMTrackTest.F.is-set (fst χ z) false) (λ t → evaluated z (x , s) (y , t) h)
            (inhabited (isConnectedPath 1 (isConnectedSubtr 2 52 (isConnectedEM {G' = ℤ/2} 53))
              (y (pt D)) (pt (K 53)))))
          (inhabited (isConnectedPath 1 (isConnectedSubtr 2 51 (isConnectedEM {G' = ℤ/2} 52))
            (x (pt D)) (pt (K 52))))

    abstract
      invariant : (z : fst (H W 59)) {u v : typ D → typ M} (p q : (w : typ D) → u w ≡ v w) →
        coHomFun∙ 59 r z ≡ E.D.On.difference D (λ w → cong f (p w)) (λ w → cong f (q w)) →
        fst χ z ≡ false
      invariant z p q h = zero z
        (λ w → L.val 52 (cong a (sym (p w) ∙ q w)))
        (λ w → L.val 53 (cong b (sym (p w) ∙ q w)))
        (h ∙ cong (E.D.class D) (funExt λ w →
          cong (L.val 59) (sym (cong-∙ f (sym (p w)) (q w))) ∙ linear (sym (p w) ∙ q w)))

open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.HITs.SetTruncation using (squash₂)
open import EMTrackTest using (module At; module F)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import PointwiseAdem using (add; E)
open import ProbeRotationColumns using (expression)
open import ProbeWideMark using (W; character; kills)
open import ProbeProjectiveRestriction using (W′; restrict; kernel)
open import ProbeProjectiveLow using (cover52; cover53; mono53)
open import R43TestTranslation using (eval)
open import R43FoldClasses using (module D)
import R43TestTranslation as Tr
import R43FoldClasses
import EMTestFibre

import ProbeProjectiveCanonical as Normal
import ProbeR43Calibrated
private module Diff = R43RestrictedDifferential using (module Along)

module A = EMTestFibre.On 58 restrict eval
module T₀ = Tr.On restrict
open A using (Map; End)

first : Map → Normal.A
first u = D.class 52 W (λ w → fst (u w))
last : Map → Normal.B
last u = D.class 53 W (λ w → snd (u w))

Ready : Map → Type
Ready u = (SqRed⁺ 53 2 (first u) ≡ 0ₕ∙ 55)
  × (expression {W} (first u) (last u) ≡ 0ₕ∙ 60) × T.∥ End u ∥₁
Good : Map → Type
Good u = Ready u × Normal.ClearAt (first u) (last u)

private
  module Silent = Diff.Along restrict character kernel kills cover52 cover53 using (invariant)
  module B = EMTestDescent.On 58 restrict eval character using (module Given)
  open A.With character using (module R)
  abstract
    property : (u : Map) → isProp (Good u)
    property u = isProp× (isProp× (squash₂ _ _) (isProp× (squash₂ _ _) T.squash₁))
      (Normal.At-map.prop (first u) (last u))
    same : (u v : Map) → Good u → Good v →
      ((j : typ W′) → u (fst restrict j) ≡ v (fst restrict j)) → T.∥ u ≡ v ∥₁
    same u v p q e = T.map2 (λ x y i w → x i w , y i w)
      (R43FoldClasses.On.In.compare W 52 (λ w → fst (u w)) (λ w → fst (v w)) x)
      (R43FoldClasses.On.In.compare W 53 (λ w → snd (u w)) (λ w → snd (v w)) y)
      where
      x : first u ≡ first v
      x = isInjective→isMono (coHomHom∙ 53 restrict) mono53 {x = first u} {y = first v}
        (sym (D.natural 52 restrict (λ w → fst (u w)))
          ∙ cong (D.class 52 W′) (funExt λ j → cong fst (e j))
          ∙ D.natural 52 restrict (λ w → fst (v w)))
      y : last u ≡ last v
      y = Normal.At-map.same (first u) (last u) (snd p) (last v)
        (subst (λ z → Normal.ClearAt z (last v)) (sym x) (snd q))
        (sym (D.natural 53 restrict (λ w → snd (u w)))
          ∙ cong (D.class 53 W′) (funExt λ j → cong snd (e j))
          ∙ D.natural 53 restrict (λ w → snd (v w)))

    mark : (u : Map) → Good u → R.Null (A.base u)
    mark u ((l , h , e) , _) = ProbeR43Calibrated.On.mark (λ w → fst (u w)) (λ w → snd (u w)) l h e

open B.Given
  (λ z p q h → Silent.invariant z (λ t i → 0ₖ 52 , p t i) (λ t i → 0ₖ 52 , q t i) h)
  Good property same mark public using (Choice; select; compare)
