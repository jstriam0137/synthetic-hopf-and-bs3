{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyMarkedGamma where

-- A live fifth observation on the bottom forces κ. After evaluating
-- on the selected γ, the fourth multiple is κν². Orienting the
-- resulting double preserves both the bottom and the seventh reading.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module TwentySeventhKernel where
  -- Read κ on the bottom cell of D, with zero seventh row on all of D.
  -- This is where ηη* is needed, to get surjectivity one dimension up.

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)

  private module CofibreKernelLift where
    -- An extension across a cell that still lands in a prescribed kernel.
    -- Surjectivity one dimension higher makes the fibre projection injective
    -- in the attaching dimension, so the attaching map also dies upstairs.
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
    open ST using (∣_∣₂)

    module At (n : ℕ) {M X Y : Pointed₀} (c : S₊∙ (suc n) →∙ M) (q : X →∙ Y)
      (onto : isSurjective (π'∘∙Hom (suc n) q)) where
      module C = PointedArrow c
      module L = π'LES q

      private
        Pr : L.fib →∙ X
        Pr = fst , refl

        projection-null : q ∘∙ Pr ≡ const∙ L.fib Y
        projection-null i .fst a = a .snd i
        projection-null i .snd j = hcomp (λ k → λ
          { (i = i0) → lUnit (q .snd) k j
          ; (i = i1) → pt Y
          ; (j = i0) → q .snd i
          ; (j = i1) → pt Y }) (q .snd (i ∨ j))

      module Along (f : M →∙ X) (k : ∣ f ∘∙ c ∣₂ ≡ 1π' (suc n))
        (z : q ∘∙ f ≡ const∙ M Y) where
        private
          module W = PointedLift q f z using (lift-square; pointed-lift)
          u = W.pointed-lift

          ker : fst (L.fib→A n) ∣ u ∘∙ c ∣₂ ≡ 1π' (suc n)
          ker = cong ∣_∣₂ (sym (∘∙-assoc Pr u c) ∙ cong (_∘∙ c) W.lift-square) ∙ k

          null : ∣ u ∘∙ c ∣₂ ≡ 1π' (suc n)
          null = T.rec (ST.squash₂ _ _)
            (λ { (v , t) → sym t ∙ L.Im-A→B⊂Ker-B→fib n v (onto v) })
            (L.Ker-fib→A⊂Im-B→fib n _ ker)

          module Extend (e : u ∘∙ c ≡ const∙ _ _) where
            a = C.specified-extension u e
            b = Pr ∘∙ a
            agree : b ∘∙ C.quotient ≡ f
            agree = ∘∙-assoc Pr a C.quotient
              ∙ cong (Pr ∘∙_) (C.specified-extension-codomain u e) ∙ W.lift-square

            kills : q ∘∙ b ≡ const∙ _ _
            kills = sym (∘∙-assoc q Pr a) ∙ cong (_∘∙ a) projection-null
              ∙ constantPointed≡ _ (funExt λ _ → refl)

        exists : T.∥ Σ[ b ∈ C.Cofiber →∙ X ] (b ∘∙ C.quotient ≡ f)
                                      × (q ∘∙ b ≡ const∙ _ _) ∥₁
        exists = T.map (λ e → Extend.b e , Extend.agree e , Extend.kills e)
                       (Iso.fun ST.PathIdTrunc₀Iso null)

  private module TodaFixedRightShift where
    -- A left translate of a triple Toda value can be realized without
    -- changing the chosen right nullhomotopy, even before truncating.
    open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr; assoc; lCancel)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    import TodaIndeterminacy
    import StemSeven.EtaPre as P
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open ST using (∣_∣₂)

    private
      cancel : {X : Type₀} {x y : X} (p : x ≡ y) (r : y ≡ y) → sym (p ∙ sym r) ∙ p ≡ r
      cancel p r = cong (_∙ p) (symDistr p (sym r)) ∙ sym (assoc r (sym p) p)
        ∙ cong (r ∙_) (lCancel p) ∙ sym (rUnit r)

    module Along {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
      (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
      module A = TodaIndeterminacy.Spheres f g h

      module Y = GroupStr (snd (π'Gr (suc m) D))
      pre = P.With.At.by h D

      abstract
        shift : (p : A.Triple.Left) (q : A.Triple.Right) (u : A.Left) →
          Σ[ p′ ∈ A.Triple.Left ] A.Triple.value p′ q ≡ fst pre ∣ u ∣₂ Y.· A.Triple.value p q
        shift p q u = p ∙ sym r , A.compare (p ∙ sym r) q
          ∙ cong ∣_∣₂ (A.difference p (p ∙ sym r) q q
            ∙ cong₂ (A.translate (A.K.representative p q))
              (cong A.L.map (cancel p r) ∙ Iso.sec A.L.comparison u)
              (cong A.R.map (lCancel q) ∙ A.R.unit))
          ∙ cong₂ Y._·_ (cong ∣_∣₂ (cong (u ∘∙_) (P.With.to-normal h)))
            (cong (A.K.value (p , q) Y.·_) (cong ∣_∣₂ (snd (post∘∙ _ f))) ∙ Y.·IdR _ ∙ sym (A.compare p q))
          where
          r : const∙ (S₊∙ (suc n)) D ≡ const∙ (S₊∙ (suc n)) D
          r = Iso.inv A.L.comparison u

        kill : isSurjective pre → T.∥ A.Triple.Left ∥₁ → (q : A.Triple.Right) →
          T.∥ Σ[ p ∈ A.Triple.Left ] A.Triple.value p q ≡ Y.1g ∥₁
        kill onto a q = T.rec T.squash₁ step a
          where
          step : (p : A.Triple.Left) → T.∥ Σ[ p′ ∈ A.Triple.Left ] A.Triple.value p′ q ≡ Y.1g ∥₁
          step p = T.rec T.squash₁ (λ v → alter (fst v) (snd v)) (onto (Y.inv x))
            where
            x : fst (π'Gr (suc m) D)
            x = A.Triple.value p q
            alter : (y : fst (π'Gr (suc n) D)) → fst pre y ≡ Y.inv x →
              T.∥ Σ[ p′ ∈ A.Triple.Left ] A.Triple.value p′ q ≡ Y.1g ∥₁
            alter = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u e →
              T.∣ fst (shift p q u) , snd (shift p q u) ∙ cong (Y._· x) e ∙ Y.·InvL x ∣₁

  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Nat.Order using (<→≢)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
  open import StableTower using (T₁₂)
  open import ThreeCellNormalized using (r; D; bottom)
  open import HopfWitnesses using (η₆₀)
  import MooreEtaCone as M
  import TwentyFourfold
  import StableTimeline
  import RhoEtaReading
  import FourteenMooreAxes

  import SixteenSource
  import SphericalBinaryHit

  open ST using (∣_∣₂)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (o₃; X₃)
    private
      module A = FourteenMooreAxes.Over t using (Early; both)
      module U = M.At.Over η₆₀ r using (module A; c)
      q = o₃ (7 , tt)

      abstract
        onto : isSurjective (π'∘∙Hom 62 q)
        onto y = T.rec T.squash₁ (λ { (v , nz) →
          SphericalBinaryHit.At.On.onto 61 q ∣ v ∣₂ nz y }) (SixteenSource.Over.product t)

      module E = CofibreKernelLift.At 61 U.c q onto using (module Along)

    Mark : D →∙ X₃ → Type₀
    Mark b = (¬ (∣ o₃ (5 , tt) ∘∙ (b ∘∙ bottom) ∣₂ ≡ 0ₕ∙ 60))
             × (∣ q ∘∙ b ∣₂ ≡ 0ₕ∙ 63)

    Witness = Σ[ b ∈ (D →∙ X₃) ] Mark b

    private
      module From (s : A.Early) where
        open TwentyFourfold.Over.Given t s using (u; module J; module W; left)
        module At (l : J.Left) (k : J.value l r ≡ 1π' 62) where
          w = J.extension l
          hit : ∣ w ∘∙ U.c ∣₂ ≡ 1π' 62
          hit = cong ∣_∣₂ (cong (w ∘∙_) (sym (W.same r))) ∙ k

          collect : (b : D →∙ X₃) → b ∘∙ U.A.quotient ≡ w → q ∘∙ b ≡ const∙ _ _ → Witness
          collect b a e = b , (λ z → fst (snd s)
            (cong (λ v → ∣ o₃ (5 , tt) ∘∙ v ∣₂) (sym restrict) ∙ z)) , cong ∣_∣₂ e
            where
            restrict : b ∘∙ bottom ≡ u
            restrict = sym (∘∙-assoc b U.A.quotient M.C.quotient)
              ∙ cong (_∘∙ M.C.quotient) a ∙ M.C.specified-extension-codomain u l

          obtain : T.∥ Witness ∥₁
          obtain = T.rec T.squash₁ (λ z → T.map
            (λ { (b , a , e) → collect b a e }) (E.Along.exists w hit z))
            (Iso.fun ST.PathIdTrunc₀Iso
              (M.Support.vanishes 61 (λ h → <→≢ (1 , refl) (sym h))
                (λ h → <→≢ (2 , refl) (sym h)) ∣ q ∘∙ w ∣₂))

        choose : T.∥ Witness ∥₁
        choose = T.rec T.squash₁ (λ { (l , k) → At.obtain l k })
          (TodaFixedRightShift.Along.kill u M.two η₆₀ (RhoEtaReading.Over.onto t) left r)

    abstract
      exists : T.∥ Witness ∥₁
      exists = T.rec T.squash₁ (λ s → From.choose (fst s)) A.both

open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInIm; IsGroupHom)
open import StableTower using (T₁₂)
open import DyadicPowers using (dyadic; natural)
open import KappaTowerFactor using (κ)
open import KappaNuSquare using (X; κν²)
open import TwentyBinaryChart using (module P)
open import TwentyChosenGamma using (D; bottom; r; γ; represents; module Model)
open import TwentyChosenHalf using (half)
import FourteenDepth
import KappaNuStable
import KappaThirdStage
import StableTimeline

import TwentyConeDetection
import TwentyConeGenerator
import TwentyConePeriods
import TwentyNormalize
import MooreEtaCone
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using (o₃; X₃; module B₀; module B₁; module B₂)
  open TwentySeventhKernel.Over t public using (Mark)
  open TwentyConeDetection.Over t public using (down)
  private
    module A = TwentyConeDetection.Over t
    module F = FourteenDepth.Over t KappaNuStable.odd using (f₃)

  value : (D →∙ X₃) → fst X
  value b = fst (π'∘∙Hom 65 (down ∘∙ b)) γ

  private
    module At (b : D →∙ X₃) (p : Mark b) where
      module M = A.AtTrack r b using (module C; module D; module V; detects)
      module R = TwentyConePeriods.On r (down ∘∙ b)
      u = b ∘∙ bottom
      x = ∣ down ∘∙ u ∣₂

      abstract
        restrict : M.C.bottom ≡ u
        restrict = ∘∙-assoc b Model.U.A.quotient MooreEtaCone.C.quotient

        compare : ∣ M.V.bottom ∣₂ ≡ x
        compare = cong ∣_∣₂ (M.D.restrict ∙ cong (down ∘∙_) restrict)

        live : A.Signal M.C.bottom
        live z = fst p (sym (cong (λ v → ∣ o₃ (5 , tt) ∘∙ v ∣₂) restrict) ∙ z)

        nonzero : ¬ (x ≡ 1π' 60)
        nonzero z = T.rec Empty.isProp⊥ (λ q → M.detects live q
          (sym (natural P.binary 2 ∣ M.V.value q ∣₂)
            ∙ cong (fst P.binary) (R.four q (compare ∙ z)) ∙ pres1 (snd P.binary))) Model.right

        image : isInIm F.f₃ x
        image = T.∣ ∣ u ∣₂ , cong ∣_∣₂ (sym
          (∘∙-assoc B₀.S.projection (B₁.S.projection ∘∙ B₂.S.projection) u
            ∙ cong (B₀.S.projection ∘∙_) (∘∙-assoc B₁.S.projection B₂.S.projection u))) ∣₁

  abstract
    bottom-hit : (b : D →∙ X₃) → Mark b → ∣ down ∘∙ (b ∘∙ bottom) ∣₂ ≡ κ
    bottom-hit b p = KappaThirdStage.Over.identify t _ (At.image b p) (At.nonzero b p)

    four : (b : D →∙ X₃) → Mark b → dyadic X 2 (value b) ≡ κν²
    four b p = T.rec (ST.squash₂ _ _) (λ { (q , e) →
      cong (dyadic X 2) (sym (cong (fst (π'∘∙Hom 65 (down ∘∙ b))) e))
      ∙ TwentyConeGenerator.Fixed.fourth-power r q (down ∘∙ b)
        (At.compare b p ∙ bottom-hit b p) }) represents

  Oriented = Σ[ b ∈ (D →∙ X₃) ] Mark b × (dyadic X 1 (value b) ≡ half)

  private
    module Normalize (b : D →∙ X₃) (p : Mark b) where
      module N = TwentyNormalize.At X₃ down b using (Normal; normalize)

      adjust : N.Normal half → Oriented
      adjust (v , t , e , a) = v , ((λ k → fst p
        (sym (cong (fst (π'∘∙Hom 59 (o₃ (5 , tt)))) e) ∙ k)) ,
        a 63 ∣ o₃ (7 , tt) ∣₂ ∙ snd p) , t

      abstract
        obtain : T.∥ Oriented ∥₁
        obtain = T.map adjust (N.normalize (four b p))

  abstract
    normalized : T.∥ Oriented ∥₁
    normalized = T.rec T.squash₁ (λ { (b , p) → Normalize.obtain b p })
      (TwentySeventhKernel.Over.exists t)
