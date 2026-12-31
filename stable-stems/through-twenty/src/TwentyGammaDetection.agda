{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyGammaDetection where

-- A fourth-stage difference with value κν² has no top observation.
-- Every lift of it to the fifth stage reads nontrivially in degree 63.
-- The two assertions follow from successive applications of Sq⁴.

open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST

private module MooreEtaNuAxis where
  -- A fourth-stage difference with value κν² has no top observation.
  -- Every lift of it to the fifth stage reads nontrivially in degree 63.
  -- The two assertions follow from successive applications of Sq⁴.

  open import AdamsStage using (Spots; module State)
  import MooreEtaCone

  private module MooreEtaNuDetection where
    -- Compare the two upper readings on a lifted coextension. These
    -- equations apply to every representative of the chosen coextension.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
    open import SeparatedCells using (H)
    open import StableProfiles using (P4; P5; R5; R6)
    open import SparseConeRows using (module Four; module Five)
    import AdamsDoubleReadout as Read
    import BinaryCellRestriction as Cell
    import MooreEtaNuCone
    import MooreEtaNuSupport
    import SparseConeRows as Rows
    import HopfReader
    import EvaluateLift
    import ReflectLiftedOperation
    open ST using (∣_∣₂)
    open IsGroupHom

    module On (η : S₊∙ 61 →∙ S₊∙ 60) (ν : S₊∙ 65 →∙ S₊∙ 62)
      (r : MooreEtaCone.At.Right η) (q : MooreEtaNuCone.At.Step.Right η ν r) where
      private
        module A = MooreEtaNuSupport.On η r
        module B = A.At ν q
        module R = Rows.On B.C B.G.small B.second B.fifth B.sixth using (fifth; fourth)
      open A using (D)
      c = B.G.c

      module Fourth {X : Pointed₀} (o : Spots P4 41 X)
        (w : D →∙ X) where
        module V = EvaluateLift.At (State.S.q P4 41 X o) using (module On; Boundary; Y; p)
        abstract
          vanishes : HopfReader.At.Detects 63 4 66 (suspMap 64 ν) →
            (b : H 66 V.Y) → V.Boundary 66 b (Four.expression 25 (R5 8)) →
            (v : S₊∙ 66 →∙ V.Y) → V.p ∘∙ v ≡ w ∘∙ c → coHomFun∙ 66 v b ≡ 0ₕ∙ 66 →
            ∣ o (5 , tt) ∘∙ w ∣₂ ≡ 0ₕ∙ 63
          vanishes sq b bd v p z = A.decide-top _ (λ nz → F.detects 66 b
            (Four.expression 25 (R5 8)) bd (λ h → B.G.upper sq
              (coHomFun∙ 63 F.evaluate (Four.fundamental 5)) (λ y → nz (sym restrict ∙ y))
                (sym (R.fourth F.evaluate) ∙ h)) z)
            where
            module F = V.On c w v p
            restrict : coHomFun∙ 63 F.B.quotient (coHomFun∙ 63 F.evaluate (Four.fundamental 5))
              ≡ ∣ o (5 , tt) ∘∙ w ∣₂
            restrict = F.restrict 63 (Four.fundamental 5)
              ∙ cong (coHomFun∙ 63 w) (Read.Component.reads P4 41 X o (5 , tt))

      module Fifth {X : Pointed₀} (o : Spots P5 40 X)
        (w : D →∙ X) where
        module V = EvaluateLift.At (State.S.q P5 40 X o) using (module On; Boundary; Y; p)
        abstract
          reflects : (b : H 66 V.Y) → V.Boundary 66 b (Five.expression 26 (R6 7)) →
            (v : S₊∙ 66 →∙ V.Y) → V.p ∘∙ v ≡ w ∘∙ c →
            ∣ o (6 , tt) ∘∙ w ∣₂ ≡ 0ₕ∙ 63 → coHomFun∙ 66 v b ≡ 0ₕ∙ 66
          reflects b bd v p z = ReflectLiftedOperation.On.reflects (State.S.q P5 40 X o) c w v p 66 b
            (Five.expression 26 (R6 7)) bd off
            (R.fifth F.evaluate ∙ cong (SqRed⁺ 63 4) restrict ∙ pres1 (snd (SqRed⁺Hom 63 4)))
            where
            module F = V.On c w v p
            off : (x : H 66 D) → coHomFun∙ 66 c x ≡ 0ₕ∙ 66
            off x = cong (coHomFun∙ 66 c) (A.above 64 (2 , refl) x)
              ∙ pres1 (snd (coHomHom∙ 66 c))
            restrict : coHomFun∙ 63 F.evaluate (Five.fundamental 6) ≡ 0ₕ∙ 63
            restrict = Cell.At.Away.inject 65 c 61 (<→≢ (3 , refl)) _
              (F.restrict 63 (Five.fundamental 6)
                ∙ cong (coHomFun∙ 63 w) (Read.Component.reads P5 40 X o (6 , tt)) ∙ z)

  private module MooreEtaNuLift where
    -- A map from D to the fourth stage lifts to the fifth as soon
    -- as its three potentially nonzero coordinates vanish.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Data.Nat using (suc)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
    open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
    open import StableProfiles using (P4)
    import MooreEtaNuSupport
    open ST using (∣_∣₂)

    module On (η : S₊∙ 61 →∙ S₊∙ 60) (r : MooreEtaCone.At.Right η)
      {X : Pointed₀} (o : Spots P4 41 X) where
      private module A = MooreEtaNuSupport.On η r
      open A using (D; bottom)
      module Over (y : D →∙ X) where
        module V = Coordinates {L = State.E.coordinates P4 41 X o} o y
          using (CoordinateZero; LiftData; merely-lift)
        module At (lo : ∣ o (3 , tt) ∘∙ (y ∘∙ bottom) ∣₂ ≡ 0ₕ∙ 60)
          (mid : ∣ o (4 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 61) (top : ∣ o (5 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 63) where
          private
            clear : V.CoordinateZero
            clear (0 , _) = A.A.small 44 (13 , refl) _
            clear (1 , _) = A.A.small 51 (6 , refl) _
            clear (2 , _) = A.A.small 53 (4 , refl) _
            clear (3 , _) = A.detect-bottom ∣ o (3 , tt) ∘∙ y ∣₂
              (cong ∣_∣₂ (∘∙-assoc (o (3 , tt)) y bottom) ∙ lo)
            clear (4 , _) = mid
            clear (5 , _) = top
            clear (6 , _) = A.above 62 (0 , refl) _
            clear (7 , _) = A.above 62 (0 , refl) _
            clear (8 , _) = A.above 64 (2 , refl) _
            clear (9 , _) = A.above 66 (4 , refl) _
            clear (10 , _) = A.above 67 (5 , refl) _
            clear (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) , ())

          abstract
            lift : T.∥ V.LiftData ∥₁
            lift = V.merely-lift clear

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import StableProfiles using (P4; P5; R5; R6)
  open import BinaryTowerLES using (V)
  open import SeparatedCells using (H)
  open import SparseConeRows using (module Four; module Five)
  import HopfReader
  import MooreEtaNuCone
  module Test = MooreEtaNuDetection using (module On)

  import EvaluateLift
  open ST using (∣_∣₂)

  module Over (X₄ : Pointed₀) (o₄ : Spots P4 41 X₄) where
    module A = State.S P4 41 X₄ o₄ using (projection; next; q)
    X₅ = A.next
    p = A.projection

    module Marked (o₅ : Spots P5 40 X₅)
      (bd₅ : EvaluateLift.At.Boundary A.q 66 ∣ o₅ (8 , tt) ∣₂ (Four.expression 25 (R5 8))) where
      module B = State.S P5 40 X₅ o₅ using (projection; next; q)
      X₆ = B.next
      q = B.projection

      module AtAxis {Z : Group₀} (f₄ : GroupHom (V 65 X₄) Z) (mono : isInjective f₄) where
        f₅ = compGroupHom (π'∘∙Hom 65 p) f₄
        f₆ = compGroupHom (π'∘∙Hom 65 q) f₅

        module At (injective : isInjective f₅) (a₆ : H 66 X₆)
          (bd₆ : EvaluateLift.At.Boundary B.q 66 a₆ (Five.expression 26 (R6 7)))
          (zero : (u : S₊∙ 66 →∙ X₆) → ∣ o₅ (8 , tt) ∘∙ (q ∘∙ u) ∣₂ ≡ 0ₕ∙ 66)
          (mark : fst Z)
          (marked : T.∥ Σ[ u ∈ (S₊∙ 66 →∙ X₆) ] (¬ (coHomFun∙ 66 u a₆ ≡ 0ₕ∙ 66)) ×
            (fst f₆ ∣ u ∣₂ ≡ mark) ∥₁)
          (η : S₊∙ 61 →∙ S₊∙ 60) (ν : S₊∙ 65 →∙ S₊∙ 62)
          (nu : HopfReader.At.Detects 63 4 66 (suspMap 64 ν)) (r : MooreEtaCone.At.Right η) where
          module Model = MooreEtaNuCone.At.Step η ν r using (module U; Right; coextension)
          D = Model.U.A.Cofiber
          bottom = Model.U.A.quotient ∘∙ MooreEtaCone.C.quotient
          module AtValue (γ : π' 66 D) (represents : T.∥ Σ[ k ∈ Model.Right ] ∣ Model.coextension k ∣₂ ≡ γ ∥₁)
            (y : D →∙ X₄) (high : fst f₄ (fst (π'∘∙Hom 65 y) γ) ≡ mark) where
            private
              module L = MooreEtaNuLift.On.Over η r o₄ y using (module At)
              abstract
                triangle : (u : S₊∙ 66 →∙ X₆) → fst f₆ ∣ u ∣₂ ≡ mark → (k : Model.Right) →
                  ∣ Model.coextension k ∣₂ ≡ γ → T.∥ p ∘∙ (q ∘∙ u) ≡ y ∘∙ Model.coextension k ∥₁
                triangle u e k d = Iso.fun ST.PathIdTrunc₀Iso
                  (isInjective→isMono f₄ mono {x = ∣ p ∘∙ (q ∘∙ u) ∣₂} {y = ∣ y ∘∙ Model.coextension k ∣₂}
                    (e ∙ sym high ∙ cong (λ z → fst f₄ (fst (π'∘∙Hom 65 y) z)) (sym d)))

                triangle′ : (z : D →∙ X₅) → p ∘∙ z ≡ y →
                  (u : S₊∙ 66 →∙ X₆) → fst f₆ ∣ u ∣₂ ≡ mark → (k : Model.Right) →
                  ∣ Model.coextension k ∣₂ ≡ γ → T.∥ q ∘∙ u ≡ z ∘∙ Model.coextension k ∥₁
                triangle′ z a u e k d = Iso.fun ST.PathIdTrunc₀Iso
                  (isInjective→isMono f₅ injective {x = ∣ q ∘∙ u ∣₂} {y = ∣ z ∘∙ Model.coextension k ∣₂}
                    (e ∙ sym high ∙ cong (λ v → fst f₄ (fst (π'∘∙Hom 65 y) v)) (sym d)
                      ∙ cong (λ v → fst f₄ ∣ v ∣₂)
                        (cong (_∘∙ Model.coextension k) (sym a) ∙ ∘∙-assoc p z (Model.coextension k))))

            abstract
              top : ∣ o₄ (5 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 63
              top = T.rec2 (ST.squash₂ _ _) (λ { (u , nz , e) (k , d) →
                T.rec (ST.squash₂ _ _) (λ s → Test.On.Fourth.vanishes η ν r k o₄ y nu
                  ∣ o₅ (8 , tt) ∣₂ bd₅
                  (q ∘∙ u) s (zero u)) (triangle u e k d) }) marked represents

              lift : ∣ o₄ (3 , tt) ∘∙ (y ∘∙ bottom) ∣₂ ≡ 0ₕ∙ 60 → ∣ o₄ (4 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 61 →
                T.∥ Σ[ z ∈ (D →∙ X₅) ] p ∘∙ z ≡ y ∥₁
              lift a b = L.At.lift a b top

              reads : (z : D →∙ X₅) → p ∘∙ z ≡ y → ¬ (∣ o₅ (6 , tt) ∘∙ z ∣₂ ≡ 0ₕ∙ 63)
              reads z a h = T.rec2 Empty.isProp⊥ (λ { (u , nz , e) (k , d) →
                T.rec Empty.isProp⊥ (λ s → nz (Test.On.Fifth.reflects η ν r k o₅ z a₆
                  bd₆ u s h)) (triangle′ z a u e k d) }) marked represents

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import StableTower using (T₁₂)
open import StableProfiles using (P5)
open import TwentyChosenGamma using (D; bottom; η₆₀; r; γ; represents; ν₆₂)
open import NuStarNu using (nu63)
open import KappaNuSquare using (κν²)
import StableTimeline
import KappaNuSquare
import NuStarNu
import BinaryCoordinate
import FourteenMooreAxes
import FourteenDepth
import KappaNuStable

open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (X₄; X₅; X₆; o₄; o₅; t₅; t₆; module B₄; module B₅; module D₀; module D₁; module D₂
    ; module D₅; module R₅′; module R₆′)
  open KappaNuSquare.Over t using (f₄; f₅; f₆; a₆; marked; injective)
  open FourteenDepth.Over t KappaNuStable.odd public using () renaming (f₄ to low)
  private
    module J = BinaryCoordinate.On 65 P5 40 X₅ o₅ (o₅ (8 , tt)) (D₅.null (8 , tt)) using (next)
    p = B₄.S.projection
    q = B₅.S.projection
    abstract
      mono : isInjective f₄
      mono x e = NuStarNu.Over.mono t _
        (D₂.vacant 65 tt _ (D₁.vacant 65 tt _ (D₀.vacant 65 tt _ e)))

  module At (y : D →∙ X₄) (high : fst f₄ (fst (π'∘∙Hom 65 y) γ) ≡ κν²) where
    private
      module N = MooreEtaNuAxis.Over.Marked.AtAxis.At.AtValue X₄ o₄ o₅
        (R₅′.incidence (snd t₅) (8 , tt)) f₄ mono injective a₆ (R₆′.incidence (snd t₆) (7 , tt))
        (λ u → J.next ∣ u ∣₂) κν² marked η₆₀ ν₆₂ nu63 r γ represents y high using (lift; reads; top)
    abstract
      top : ∣ o₄ (5 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 63
      top = N.top

      bottom-zero : fst low ∣ y ∘∙ bottom ∣₂ ≡ 1π' 60 → ∣ o₄ (3 , tt) ∘∙ (y ∘∙ bottom) ∣₂ ≡ 0ₕ∙ 60
      bottom-zero = FourteenMooreAxes.Over.D.invisible t ∣ y ∘∙ bottom ∣₂

      lift : fst low ∣ y ∘∙ bottom ∣₂ ≡ 1π' 60 → ∣ o₄ (4 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 61 →
        T.∥ Σ[ z ∈ (D →∙ X₅) ] p ∘∙ z ≡ y ∥₁
      lift a = N.lift (FourteenMooreAxes.Over.D.invisible t ∣ y ∘∙ bottom ∣₂ a)

      reads : (z : D →∙ X₅) → p ∘∙ z ≡ y → ¬ (∣ o₅ (6 , tt) ∘∙ z ∣₂ ≡ 0ₕ∙ 63)
      reads = N.reads
