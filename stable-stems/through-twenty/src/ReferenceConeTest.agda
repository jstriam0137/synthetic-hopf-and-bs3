{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReferenceConeTest where

-- The third component of a relative difference is measured by
-- comparing the actual third tracks on the reference summand.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import AdamsTerms using (H)
import AdamsTerms

private module EMWedgeComparison where
  -- On a wedge, only the restriction to the measured summand is
  -- needed. Compare lifts belonging to two different fibre sequences
  -- and carry the full homotopy relating their projections.

  private module EMConeLift where
    -- Identify the relative class of a lifted map. Its null track
    -- includes exactly the homotopy used to compare projections.

    open IsGroupHom
    open import EMTrackTest using (module F)
    import EMTrackTest
    import EMConeDifference
    open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-mapping-sec; cone-to-map)
    import EvaluateLift

    module At (k : ℕ) {X Y L : Pointed₀} (f : X →∙ Y) (θ : Y →∙ Y)
        (q : Y →∙ L) (a : X →∙ fiber∙ q)
        (square : EvaluateLift.At.p q ∘∙ a ≡ θ ∘∙ f) where
      module A = EMConeDifference.At k f
      open A.D using (n; B)
      open A using (Null; extend; K)
      module E = EvaluateLift.At q
      module V = E.On f θ a square using (evaluate)
      module P = PointedArrow f
      compare : (x : typ X) → fst (fst a x) ≡ fst θ (fst f x)
      compare x i = fst (square i) x
      module Via (w : L →∙ K (suc n)) where
        u : typ Y → B
        u y = fst w (fst q (fst θ y))
        p : Null u
        p x = cong (fst (w ∘∙ q)) (sym (compare x)) ∙ cong (fst w) (snd (fst a x)) ∙ snd w

        private
          z = w ∘∙ V.evaluate
          t = fst (w ∘∙ E.E.evaluation)
          abstract
            edge : (x : typ X) → sym (snd z) ∙ cong (fst z) (push x) ≡ sym (p x)
            edge x =
              cong₂ _∙_ (cong sym (cong (_∙ snd w) (cong (cong (fst w)) (sym (rUnit refl))) ∙ sym (lUnit (snd w))))
                (cong-∙ t (push (fst a x)) (cong inr (compare x)))
              ∙ assoc (sym (snd w)) (cong (fst w) (sym (snd (fst a x)))) (cong (fst (w ∘∙ q)) (compare x))
              ∙ cong (_∙ cong (fst (w ∘∙ q)) (compare x)) (sym (symDistr (cong (fst w) (snd (fst a x))) (snd w)))
              ∙ sym (symDistr (cong (fst (w ∘∙ q)) (sym (compare x))) (cong (fst w) (snd (fst a x)) ∙ snd w))

        abstract
          formula : coHomFun∙ (suc n) V.evaluate ∣ w ∣₂ ≡ ∣ extend u p ∣₂
          formula = cong ∣_∣₂ (sym (cofiber-mapping-sec (fst f) (K (suc n)) z)
            ∙ cong (λ l → cone-to-map (fst f) (K (suc n)) (u , l)) (funExt edge))

  private module EMConeMeasurement where
    -- Measuring an unspecified preimage of a connecting class.
    -- If the character kills restrictions, the result can be read
    -- directly from the nullhomotopies on the two sides.

    import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
    open IsGroupHom
    open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
    open import Cubical.Data.Bool using (false)
    open import EMTrackTest using (module F)
    import EMTrackTest
    import EMConeDifference

    module At (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y)
        (ψ : AbGroupHom (H X (suc k)) Scalars)
        (silent : (a : fst (H Y (suc k))) → fst ψ (coHomFun∙ (suc k) f a) ≡ false) where
      module A = EMConeDifference.At k f
      open A using (∂; Null; extend; module G)
      open A.D using (n; B)
      private
        module L = LES.Sequence f ℤ/2 n using (kernel-connecting-image-restriction)
        module R = AbGroupStr (snd (H X n))
        module S = EMTrackTest.At.On k X ψ using (read)
        abstract
          vanishes : (a : fst (H X n)) → fst ∂ a ≡ 0ₕ∙ (suc n) → fst ψ a ≡ false
          vanishes a e = T.rec (F.is-set _ _) (λ { (v , t) → sym (cong (fst ψ) t) ∙ silent v })
            (L.kernel-connecting-image-restriction a e)
      abstract
        invariant : (a b : fst (H X n)) → fst ∂ a ≡ fst ∂ b → fst ψ a ≡ fst ψ b
        invariant a b e = sym (F.+IdR _) ∙ cong (fst ψ a F.+_) (sym z)
          ∙ F.+Assoc _ _ _ ∙ cong (F._+ fst ψ b)
            (sym (pres· (snd ψ) a a) ∙ cong (fst ψ) (AdamsTerms.At.red-two X n a) ∙ pres1 (snd ψ)) ∙ F.+IdL _
          where
          z : fst ψ a F.+ fst ψ b ≡ false
          z = sym (pres· (snd ψ) a b) ∙ vanishes (a R.+ b)
            (pres· (snd ∂) a b ∙ cong (G._+ fst ∂ b) e ∙ AdamsTerms.At.red-two A.Cone.Cofiber (suc n) (fst ∂ b))

        evaluate : (u v : typ Y → B) (p : Null u) (q : Null v) (h : (y : typ Y) → u y ≡ v y)
          (a : fst (H X n)) → fst ∂ a ≡ ∣ extend u p ∣₂ G.+ ∣ extend v q ∣₂ →
          fst ψ a ≡ S.read p (λ x → h (fst f x) ∙ q x)
        evaluate u v p q h a e = invariant a (A.D.class X (A.Pair.w u v p q h))
          (e ∙ sym (A.Pair.formula u v p q h))

  open IsGroupHom
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import Cubical.Data.Bool using (false)
  open import EMTrackTest using (module F)
  import EMTrackTest
  import EvaluateLift
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  import PointedWedge

  module Over (k : ℕ) {D U Y L L′ : Pointed₀}
      (q : Y →∙ L) (q′ : Y →∙ L′) (θ : Y →∙ Y)
      (x : D →∙ fiber∙ q) (y : D →∙ fiber∙ q′)
      (j : U →∙ fiber∙ q) (l : U →∙ fiber∙ q′) where
    module A = PointedWedge.On D U
    module V = EMTrackTest.At k
    open V.D using (n)
    open A using (W; glue; right)
    P = EvaluateLift.At.p q
    Q = EvaluateLift.At.p q′
    u = P ∘∙ x
    g = P ∘∙ j
    f = glue u g
    K = EM∙ ℤ/2
    module Along (d : Q ∘∙ y ≡ θ ∘∙ u) (r : Q ∘∙ l ≡ θ ∘∙ g) where
      module M = EMConeLift.At k f (idfun∙ Y) q (glue x j)
        (A.natural P x j ∙ sym (∘∙-idʳ f)) using (module A; module V; module Via; compare)
      module N = EMConeLift.At k f θ q′ (glue y l) (A.change Q y l θ u g d r)
        using (module V; module Via; compare)
      private
        abstract
          first : (s : typ U) → M.compare (inr s) ≡ refl
          first s = cong-∙ ev (A.natural P x j) (sym (∘∙-idʳ f))
            ∙ cong (_∙ refl) (A.natural-right P x j s) ∙ sym (rUnit refl)
            where
            ev : (W →∙ Y) → typ Y
            ev a = fst a (inr s)
          second : (s : typ U) → N.compare (inr s) ≡ cong (λ z → fst z s) r
          second = A.change-right Q y l θ u g d r

      module Slots (a : L →∙ K (suc n)) (b : L′ →∙ K (suc n))
          (h : (z : typ Y) → fst a (fst q z) ≡ fst b (fst q′ (fst θ z))) where
        module I = M.Via a using (formula; p; u)
        module J = N.Via b using (formula; p; u)
        left : (s : typ U) → I.u (fst g s) ≡ pt (K (suc n))
        left s = cong (fst a) (snd (fst j s)) ∙ snd a
        right-null : (s : typ U) → J.u (fst g s) ≡ pt (K (suc n))
        right-null s = cong (fst (b ∘∙ q′)) (sym (cong (λ z → fst z s) r))
          ∙ cong (fst b) (snd (fst l s)) ∙ snd b

        Given : fst (H W n) → Type
        Given t = fst M.A.∂ t ≡ coHomFun∙ (suc n) M.V.evaluate ∣ a ∣₂ M.A.G.+
          coHomFun∙ (suc n) N.V.evaluate ∣ b ∣₂

        module Test (ψ : AbGroupHom (H U n) Scalars)
            (silent : (a : fst (H Y n)) → fst ψ (coHomFun∙ n g a) ≡ false) where
          private
            φ = compGroupHom (coHomHom∙ n right) ψ
            abstract
              silent′ : (a : fst (H Y n)) → fst φ (coHomFun∙ n f a) ≡ false
              silent′ a = cong (fst ψ) (Functor.compose ℤ/2 n right f a
                ∙ cong (λ z → coHomFun∙ n z a) (A.second u g)) ∙ silent a
              pull : V.D.On.difference U (λ s → I.p (inr s))
                  (λ s → h (fst g s) ∙ J.p (inr s)) ≡
                V.D.On.difference U left (λ s → h (fst g s) ∙ right-null s)
              pull = cong₂ (V.D.On.difference U)
                (funExt λ s → cong (λ p → cong (fst (a ∘∙ q)) (sym p) ∙ left s) (first s) ∙ sym (lUnit _))
                (funExt λ s → cong (λ p → h (fst g s) ∙ cong (fst (b ∘∙ q′)) (sym p)
                  ∙ cong (fst b) (snd (fst l s)) ∙ snd b) (second s))
          abstract
            evaluate : (t : fst (H W n)) → Given t →
              fst ψ (coHomFun∙ n right t) ≡ V.On.read U ψ left (λ s → h (fst g s) ∙ right-null s)
            evaluate t e = EMConeMeasurement.At.evaluate k f φ silent′ I.u J.u I.p J.p h t
              (e ∙ cong₂ M.A.G._+_ I.formula J.formula)
              ∙ cong (fst ψ) (sym (V.D.natural right (λ s → V.D.δ (I.p s) (h (fst f s) ∙ J.p s))) ∙ pull)

open IsGroupHom
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import Cubical.Data.Bool using (false)
open import EMTrackTest using (module F)
import EMTrackTest
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import SuspendedProjectiveClass using (K)
open import PartialFifthRow using (module M)

module E = EMTrackTest.At 58
module Over {D U W Y : Pointed₀} (r : W →∙ U) (ψ : AbGroupHom (H W 59) Scalars)
    (q q′ : Y →∙ M.L) (θ : Y →∙ Y)
    (x : D →∙ fiber∙ q) (y : D →∙ fiber∙ q′)
    (j : U →∙ fiber∙ q) (l : U →∙ fiber∙ q′) where
  module A = EMWedgeComparison.Over 58 q q′ θ x y j l using (Q; g; u; module A; module Along)
  open A using (Q; g; u)
  z = M.at (3 , tt) ∘∙ q
  z′ = M.at (3 , tt) ∘∙ q′
  φ = compGroupHom (coHomHom∙ 59 r) ψ
  module S = E.On W ψ

  module Along (d : Q ∘∙ y ≡ θ ∘∙ u) (p : Q ∘∙ l ≡ θ ∘∙ g)
      (h : (a : typ Y) → fst z a ≡ fst z′ (fst θ a)) where
    module V = A.Along.Slots d p (M.at (3 , tt)) (M.at (3 , tt)) h using (Given; left; right-null; module Test)
    open V public using (Given)
    left : (s : typ U) → fst z (fst g s) ≡ 0ₖ 60
    left s i = snd (fst j s) i (3 , tt)
    right : (s : typ U) → fst z (fst g s) ≡ 0ₖ 60
    right s = h (fst g s) ∙ cong (fst z′) (sym (cong (λ b → fst b s) p))
      ∙ (λ i → snd (fst l s) i (3 , tt))
    module Inert (silent : (a : fst (H Y 59)) → fst ψ (coHomFun∙ 59 (g ∘∙ r) a) ≡ false) where
      private
        abstract
          small : (a : fst (H Y 59)) → fst φ (coHomFun∙ 59 g a) ≡ false
          small a = cong (fst ψ) (Functor.compose ℤ/2 59 r g a) ∙ silent a
          compare : E.D.On.difference U V.left (λ s → h (fst g s) ∙ V.right-null s)
              ≡ E.D.On.difference U left right
          compare = cong₂ (E.D.On.difference U)
            (funExt λ s → sym (rUnit (left s)))
            (funExt λ s → cong (h (fst g s) ∙_) (cong (cong (fst z′) (sym (cong (λ b → fst b s) p)) ∙_)
              (sym (rUnit (λ i → snd (fst l s) i (3 , tt))))))

      abstract
        value : (t : fst (H A.A.W 59)) → Given t →
          fst φ (coHomFun∙ 59 A.A.right t) ≡
          S.read (λ s → left (fst r s)) (λ s → right (fst r s))
        value t e = V.Test.evaluate φ small t e
          ∙ cong (fst φ) compare ∙ cong (fst ψ)
              (sym (E.D.natural r (λ s → E.D.δ (left s) (right s))))
