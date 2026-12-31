{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedSectionComparison where

-- Two lifts selected from a common reference compare with zero
-- defect. The maps of the base may change, provided the triangle
-- of adjustments commutes. No coherence of the row homotopies
-- needs to be imposed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H)

private module EMMarkedAlignment where
  -- If global track differences are invisible, two tracks
  -- normalized through a common mark have zero relative reading
  -- along every comparison of the global endpoints.
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import PointwiseAdem using (E)
  open import EMTrackTest using (module At; module F)
  open IsGroupHom
  import EMTrackMark as Marks

  module AtTest (k : ℕ) {W Y : Pointed₀} (r : W →∙ Y) (ψ : AbGroupHom (H W (suc k)) Scalars)
      (silent : (a : fst (H Y (suc k))) → fst ψ (coHomFun∙ (suc k) r a) ≡ false) where
    module A = At k
    module S = A.On W ψ
    module R = Marks.Over.AtTest k W ψ using (Null)
    module D = A.D using (module On; B; n; natural; δ)
    open D using (B)
    open D.On W using (Track; difference; before; after)
    open Marks.Over k W using (origin)
    pull : (typ Y → B) → typ W → B
    pull u s = u (fst r s)
    module Given {z : typ Y → B} (m : R.Null (pull z)) where
      route : {f : typ Y → B} → D.On.Track Y z f → Track (pull f) origin → Track (pull z) origin
      route i p s = i (fst r s) ∙ p s
      private
        abstract
          same : (p q : Track (pull z) origin) → fst m p ≡ false → fst m q ≡ false → S.read p q ≡ false
          same p q x y = sym (F.+IdR _) ∙ cong (S.read p q F.+_) (sym y)
            ∙ sym (snd (snd m) p q) ∙ x

          independent : {g : typ Y → B} (i j : D.On.Track Y z g) (q : Track (pull g) origin) →
            S.read (route i q) (route j q) ≡ false
          independent i j q = cong (fst ψ) (after (λ s → i (fst r s)) (λ s → j (fst r s)) q
            ∙ D.natural r (λ s → D.δ (i s) (j s))) ∙ silent (D.On.difference Y i j)
      abstract
        align : {f g : typ Y → B} (i : D.On.Track Y z f) (j : D.On.Track Y z g)
          (h : D.On.Track Y f g) (p : Track (pull f) origin) (q : Track (pull g) origin) →
          fst m (route i p) ≡ false → fst m (route j q) ≡ false →
          S.read p (λ s → h (fst r s) ∙ q s) ≡ false
        align {f} {g} i j h p q a b = sym (cong (fst ψ) (before (λ s → i (fst r s)) p (λ s → h (fst r s) ∙ q s)))
          ∙ cong (S.read (route i p)) (funExt λ s → assoc (i (fst r s)) (h (fst r s)) (q s))
          ∙ S.compose (route i p) (route j q) (route l q)
          ∙ cong₂ F._+_ (same (route i p) (route j q) a b) (independent j l q)
          ∙ F.+IdR false
          where l : D.On.Track Y z g
                l s = i s ∙ h s

private module MarkedThirdSection where
  -- A prescribed score on the third nullhomotopy is realizable by
  -- changing just that coordinate. The loop used for this change
  -- lives on U, even though its effect is measured on W.
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool using (Bool; false; true)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import SuspendedProjectiveClass using (K)
  open import PartialFifthRow using (module M)
  open import EMTrackTest using (module F)
  import EMTrackTest
  import EMTrackMark
  import FibreLiftTracks

  module Over {U W Y : Pointed₀} (r : W →∙ U) (ψ : AbGroupHom (H W 59) Scalars)
      (q : Y →∙ M.L) (g : U →∙ Y) where
    module A = FibreLiftTracks.At q g
    module E = EMTrackTest.At 58 using (module D; module On)
    module S = E.On W ψ
    module R = EMTrackMark.Over.AtTest 58 W ψ using (Null)
    open E.D.On W using (Track)
    z = M.at (3 , tt) ∘∙ q

    third : A.Null → (u : typ U) → fst z (fst g u) ≡ pt (K 60)
    third t u i = t u i (3 , tt)

    replace : (t : A.Null) → ((u : typ U) → fst z (fst g u) ≡ pt (K 60)) → A.Null
    replace t h u i (0 , tt) = t u i (0 , tt)
    replace t h u i (1 , tt) = t u i (1 , tt)
    replace t h u i (2 , tt) = t u i (2 , tt)
    replace t h u i (3 , tt) = h u i
    replace t h u i (4 , tt) = t u i (4 , tt)
    replace t h u i (5 , tt) = t u i (5 , tt)

    module At {a : typ W → typ (K 60)} (start : Track a (fst (z ∘∙ (g ∘∙ r)))) (mark : R.Null a) where
      route : A.Null → Track a (λ _ → pt (K 60))
      route t s = start s ∙ third t (fst r s)
      score : A.Null → Bool
      score t = fst mark (route t)
      Chosen = Σ[ v ∈ A.Section ] score (fst v) ≡ false

      module Live (v : U →∙ K 59) (e : fst ψ (coHomFun∙ 59 r ∣ v ∣₂) ≡ true) where
        pivot : A.Null → A.Null
        pivot t = replace t (λ u → third t u ∙ cup-loop 59 (fst v u))
        private
          cancel : (i : Bool) → true ≡ true F.+ i → i ≡ false
          cancel false p = refl
          cancel true p = p

          abstract
            change : (t : A.Null) → S.read (route t) (route (pivot t)) ≡ true
            change t = cong (fst ψ) (E.D.On.before W start (λ s → third t (fst r s))
              (λ s → third (pivot t) (fst r s))) ∙ S.along (λ s → third t (fst r s)) (v ∘∙ r) ∙ e

            shift : (t : A.Null) → score t ≡ true → score (pivot t) ≡ false
            shift t u = cancel _ (sym u ∙ snd (snd mark) (route t) (route (pivot t))
              ∙ cong (F._+ score (pivot t)) (change t))
          pick : A.Null → Σ[ t ∈ A.Null ] score t ≡ false
          pick t = select (score t) refl
            where
            select : (i : Bool) → score t ≡ i → Σ[ d ∈ A.Null ] score d ≡ false
            select false u = t , u
            select true u = pivot t , shift t u
        abstract
          obtain : T.∥ A.Null ∥₁ → T.∥ Chosen ∥₁
          obtain = T.rec T.squash₁ λ t → T.map
            (λ p → (fst (pick t) , p) , snd (pick t))
            (A.base (isConnectedSubtr 3 40 M.connected) (fst (pick t)))

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import SuspendedProjectiveClass using (K)
open import PartialFifthRow using (module M)
open import EMTrackTest using (module F)
import EMTrackTest
import EMTrackMark
import FibreLiftTracks

import ReferenceConeTest

module At {W U Y : Pointed₀} (r : W →∙ U) (ψ : AbGroupHom (H W 59) Scalars)
    (g : U →∙ Y) (z : Y →∙ K 60) where
  module A = EMTrackMark.Over.AtTest 58 W ψ
  module D = EMTrackTest.At.D 58
  u = g ∘∙ r
  module Given (silent : (b : fst (H Y 59)) → fst ψ (coHomFun∙ 59 u b) ≡ false)
      (mark : A.Null (fst (z ∘∙ u))) where
    module Side (q : Y →∙ M.L) (f : Y →∙ Y) where
      module J = MarkedThirdSection.Over r ψ q (f ∘∙ g) using (z; module A; module At; third)
      module S = J.A
      Row = D.On.Track Y (fst z) (fst (J.z ∘∙ f))
      module With (i : Row) = J.At {fst (z ∘∙ u)} (λ w → i (fst u w)) mark using (Chosen; module Live)
      Choice = Σ[ i ∈ Row ] With.Chosen i
      section : Choice → S.Section
      section p = fst (snd p)
      ref : Choice → U →∙ fiber∙ q
      ref p = S.map (section p)

      abstract
        inert : (p : Choice) (b : fst (H Y 59)) →
          fst ψ (coHomFun∙ 59 ((S.proj ∘∙ ref p) ∘∙ r) b) ≡ false
        inert p b = cong (fst ψ) (Functor.homotopy ℤ/2 59 ((S.proj ∘∙ ref p) ∘∙ r) (f ∘∙ u) (λ w → refl) b
            ∙ sym (Functor.compose ℤ/2 59 u f b))
          ∙ silent (coHomFun∙ 59 f b)
        obtain : (v : U →∙ K 59) → fst ψ (coHomFun∙ 59 r ∣ v ∣₂) ≡ true →
          ∣ J.z ∘∙ f ∣₂ ≡ ∣ z ∣₂ → T.∥ S.Null ∥₁ → T.∥ Choice ∥₁
        obtain v e h a = T.rec T.squash₁ (λ i → T.map (i ,_) (With.Live.obtain i v e a))
          (T.map (λ b x j → fst (b j) x) (Iso.fun ST.PathIdTrunc₀Iso (sym h)))

    module Pair (q q′ : Y →∙ M.L) (f f′ : Y →∙ Y) (θ : Y →∙ Y) (e : f′ ≡ θ ∘∙ f)
        (a : Side.Choice q f) (b : Side.Choice q′ f′) where
      private module I = Side q f
      module J = Side q′ f′
      private
        path = cong (_∘∙ g) e ∙ ∘∙-assoc θ f g
        module C = FibreLiftTracks.Compare q q′ (f ∘∙ g) (f′ ∘∙ g) θ path (I.section a) (J.section b) using (square; compute)
      open C public using (square)
      module With (h : D.On.Track Y (fst I.J.z) (fst (J.J.z ∘∙ θ))) where
        private
          φ : D.On.Track Y (fst (I.J.z ∘∙ f)) (fst (J.J.z ∘∙ f′))
          φ y = h (fst f y) ∙ cong (fst J.J.z) (sym (cong (λ b → fst b y) e))
          abstract
            computes : (s : typ U) →
              cong (λ z → fst z s) square ≡ cong (λ b → fst b (fst g s)) e
            computes s = C.compute s ∙ cong-∙ (λ z → fst z s) (cong (_∘∙ g) e) (∘∙-assoc θ f g)
              ∙ sym (rUnit _)
        module On {B : Pointed₀} (x : B →∙ fiber∙ q) (y : B →∙ fiber∙ q′)
            (d : J.S.proj ∘∙ y ≡ θ ∘∙ (I.S.proj ∘∙ x)) where
          module R = ReferenceConeTest.Over r ψ q q′ θ x y (I.ref a) (J.ref b) using (φ; module A; module S; module Along)
          private module T₀ = R.Along d square h using (right; Given; module Inert)
          private
            module V = EMMarkedAlignment.AtTest.Given 58 u ψ silent {fst z} mark using (align)
            p : (w : typ W) → fst I.J.z (fst f (fst u w)) ≡ pt (K 60)
            p w = I.J.third (fst (I.section a)) (fst r w)
            s : (w : typ W) → fst J.J.z (fst f′ (fst u w)) ≡ pt (K 60)
            s w = J.J.third (fst (J.section b)) (fst r w)
            abstract
              agrees : (w : typ W) → T₀.right (fst r w) ≡ φ (fst u w) ∙ s w
              agrees w = cong (λ l → h (fst f (fst u w)) ∙ cong (fst J.J.z) (sym l) ∙ s w)
                (computes (fst r w)) ∙ assoc (h (fst f (fst u w)))
                (cong (fst J.J.z) (sym (cong (λ b → fst b (fst u w)) e))) (s w)
          abstract
            clear : (t : fst (H R.A.A.W 59)) → T₀.Given t →
              fst R.φ (coHomFun∙ 59 R.A.A.right t) ≡ false
            clear t m = T₀.Inert.value (I.inert a) t m
              ∙ cong (R.S.read p) (funExt agrees)
              ∙ V.align {f = fst (I.J.z ∘∙ f)} {g = fst (J.J.z ∘∙ f′)} (fst a) (fst b) φ p s (snd (snd a)) (snd (snd b))
