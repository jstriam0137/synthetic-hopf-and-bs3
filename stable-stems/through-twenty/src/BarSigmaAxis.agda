{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BarSigmaAxis where

-- A representative of ⟨σ²,η,ν⟩ at S⁴⁶ detected by c₂.
-- The crucial null σ²η = 0 lifts to the second stage because
-- both preceding projections are injective in degree 61.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import HopfReader
import Toda

private module BarSigmaReading where
  -- The R₃[9] row restricts to Sq⁴Sq² on this three-cell complex.
  -- Evaluate it on the square formed by the Toda representative
  -- and a lift to the third stage of the binary tower.

  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  import HopfInvariantOne.Geometry.SteenrodConnecting as Sq

  private module BarSigmaCone where
    -- The coextension of ν in Cη gives a three-cell complex in
    -- degrees 60, 62 and 66. Sq² sees the bottom pair and Sq⁴ sees
    -- the quotient pair. Thus Sq⁴Sq² detects any bottom generator.
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
    import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
    import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
    import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
    import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
    open import SeparatedCells using (H)
    import CompareTop

    module At (η : S₊∙ 61 →∙ S₊∙ 60) (ν : S₊∙ 64 →∙ S₊∙ 61) where
      module C = PointedArrow η
      module E = Toda.Triple (idfun∙ (S₊∙ 60)) η ν using (Right; coextension; lift; projection)
      open E public using (Right; coextension; projection)
      private
        module Support = Cells.At 60 59 η using (vanishes)
        module Coordinates = SeparatedCells.Cone 59 58 η (0 , refl) using (generator)
        gap : (x : H 65 C.Cofiber) → x ≡ 0ₕ∙ 65
        gap = Support.vanishes 63 (λ p → <→≢ (2 , refl) (sym p)) (λ p → <→≢ (4 , refl) (sym p))

      module Over (r : Right) where
        c = coextension r
        module A = PointedArrow c
        private
          module R = CompareTop.Attach.Along 60 62 (2 , refl) c (suspMap 63 ν) projection (E.lift r) gap
          gen : H 62 (S₊∙ 62)
          gen = ST.∣ Sphere.Initial.fundamental 61 ∣₂

        abstract
          small : (d : ℕ) → 2 + d < 60 → (x : H (2 + d) A.Cofiber) → x ≡ 0ₕ∙ (2 + d)
          small d low x = T.rec (ST.squash₂ _ _) (λ { (z , p) → sym p
            ∙ cong (fst L.connecting)
              (Sphere.Initial.other-degree 64 d (λ t → <→≢ (<-trans low (5 , refl)) (cong suc t)) z)
            ∙ IsGroupHom.pres1 (snd L.connecting) }) (L.kernel-quotient-image-connecting x
              (Support.vanishes d (λ p → <→≢ (<-trans low (1 , refl)) (cong suc p)) (<→≢ low) _))
            where module L = LES.Sequence c ℤ/2 (suc d)

          upper : HopfReader.At.Detects 62 4 65 (suspMap 63 ν) →
            (x : H 62 A.Cofiber) → ¬ (coHomFun∙ 62 A.quotient x ≡ 0ₕ∙ 62) →
            ¬ (Sq.SqRed⁺ 62 4 x ≡ 0ₕ∙ 66)
          upper sq x nz zero = T.rec Empty.isProp⊥ (λ { (y , p , e) →
            sq y (λ q → Parity.Sphere.fundamental-nonzero 60 (sym p ∙ q))
              (R.reflects (Sq.SqRed⁺ 62 4 y)
                (Sq.SqRed⁺-natural 62 4 R.F.map y ∙ cong (Sq.SqRed⁺ 62 4) e ∙ zero)) })
            (R.extends gen x (Coordinates.generator _ nz))

          detects : HopfReader.At.Detects 60 2 61 η → HopfReader.At.Detects 62 4 65 (suspMap 63 ν) →
            (x : H 60 A.Cofiber) → ¬ (coHomFun∙ 60 C.quotient (coHomFun∙ 60 A.quotient x) ≡ 0ₕ∙ 60) →
            ¬ (Sq.SqRed⁺ 62 4 (Sq.SqRed⁺ 60 2 x) ≡ 0ₕ∙ 66)
          detects h k x nz = upper k (Sq.SqRed⁺ 60 2 x) (λ z →
            h _ nz (sym (Sq.SqRed⁺-natural 60 2 A.quotient x) ∙ z))

  open import Cubical.Data.List using ([]; _∷_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat.Order using (<-+ˡ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open import SteenrodChains using (Chain; _#_)
  open import AdamsStage using (Spots; module State)
  open import AdamsTerms using (module At)
  open import FreeSteenrodLayer using (module Layer)
  open import StableProfiles using (P2; R3)
  import AdamsDoubleReadout as Read
  import RestrictRow

  import EvaluateLift
  open ST using (∣_∣₂)

  private
    module E = Layer P2 43 using (module C; L; expression; fundamental; term)
    module R = RestrictRow.AtLayer P2 42 22
    head = 6 # (4 ∷ 2 ∷ [])
    tail : Chain → Chain
    tail [] = []
    tail (i ∷ l) = l

    abstract
      composite : E.term 22 head ≡ Sq.SqRed⁺ 62 4 (Sq.SqRed⁺ 60 2 (E.fundamental 6))
      composite = At.R.faithful E.L 66 _ _ (E.C.actual 22 head refl
        ∙ sym (At.R.word-agrees E.L 60 (4 ∷ 2 ∷ []) (E.fundamental 6)))

  module On (η : S₊∙ 61 →∙ S₊∙ 60) (ν : S₊∙ 64 →∙ S₊∙ 61) where
    module M = BarSigmaCone.At η ν using (module C; module Over; Right; coextension)
    private
      abstract
        leading : (r : M.Right) (z : M.Over.A.Cofiber r →∙ E.L) →
          coHomFun∙ 66 z (E.expression 22 (R3 9)) ≡
            Sq.SqRed⁺ 62 4 (Sq.SqRed⁺ 60 2 (coHomFun∙ 60 z (E.fundamental 6)))
        leading r z = R.On.leading 16 (6 , refl) {M.Over.A.Cofiber r}
          (λ i j → M.Over.small r _ (<-+ˡ {k = 44} j)) z head (tail (R3 9)) tt
          ∙ cong (coHomFun∙ 66 z) composite
          ∙ Sq.SqRed⁺-natural 62 4 z (Sq.SqRed⁺ 60 2 (E.fundamental 6))
          ∙ cong (Sq.SqRed⁺ 62 4) (Sq.SqRed⁺-natural 60 2 z (E.fundamental 6))

    module Given {X : Pointed₀} (o : Spots P2 43 X) (u : S₊∙ 60 →∙ X) where
      module A = State P2 43 X o
      module V = EvaluateLift.At A.S.q using (module On; Boundary; Y; p)
      module J = Toda.Triple u η ν using (Left; extension)
      module B = Exact.Functor ℤ/2 60
      module L = Read.At 58 using (Reads)
      module K = Read.At 63 using (Reads)
      abstract
        reads : HopfReader.At.Detects 60 2 61 η → HopfReader.At.Detects 62 4 65 (suspMap 63 ν) →
          L.Reads u ∣ o (6 , tt) ∣₂ →
          (b : V.Y →∙ EM∙ ℤ/2 65) → V.Boundary 65 ∣ b ∣₂ (E.expression 22 (R3 9)) →
          (l : J.Left) (r : M.Right) (v : S₊∙ 65 →∙ V.Y) →
          V.p ∘∙ v ≡ J.extension l ∘∙ M.coextension r → K.Reads v ∣ b ∣₂
        reads e n nz b bd l r v p = F.detects 65 ∣ b ∣₂ (E.expression 22 (R3 9)) bd
          (λ z → M.Over.detects r e n (coHomFun∙ 60 F.evaluate (E.fundamental 6))
            (λ a → nz (sym first ∙ a)) (sym (leading r F.evaluate) ∙ z))
          where
          module F = V.On (M.coextension r) (J.extension l) v p
          first : coHomFun∙ 60 M.C.quotient
            (coHomFun∙ 60 F.B.quotient (coHomFun∙ 60 F.evaluate (E.fundamental 6))) ≡
            coHomFun∙ 60 u ∣ o (6 , tt) ∣₂
          first = cong (coHomFun∙ 60 M.C.quotient) (F.restrict 60 (E.fundamental 6))
            ∙ B.compose M.C.quotient (J.extension l) _
            ∙ cong (λ z → coHomFun∙ 60 z _) (M.C.specified-extension-codomain u l)
            ∙ cong (coHomFun∙ 60 u) (Read.Component.reads P2 43 X o (6 , tt))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order using (≤-refl)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import StableStems.Range using (module Stem)
open import VanishingClient using (fourth)
open import StableAugmentation using (module Origin)
open import StableTower
open import HopfWitnesses using (ν; σ₄₆; σ₅₃; η₆₀; ν₆₁; sigma46; sigma53; eta60)
import CayleyDicksonPointedProjection as Quaternionic
import StemThree.SphereThomSqFour as Four
import StableTimeline
import StableHopfReadings
import AdamsDoubleReadout as Read
import EtaSuspensionBridge
import FifteenEtaSquare
import KappaNuSphere
import FourteenStable
import LiftRepresentatives
import RaisedHopf

import TodaPostcomposition
open ST using (∣_∣₂)
open IsGroupHom

sq = σ₄₆ ∘∙ σ₅₃
module Bracket = Toda.Triple sq η₆₀ ν₆₁ using (InBracket; Right)
private
  module Q = Quaternionic.Q.Hopf.Uniform
  module N = RaisedHopf.At 6 3 4 ν ≤-refl (Four.Family.witness Q.family Q.northChart Q.totalEquiv)
    using (detects)
  module B = Stem 15
  module R = BarSigmaReading.On η₆₀ ν₆₁
  abstract
    nu62 : HopfReader.At.Detects 62 4 65 (suspMap 63 ν₆₁)
    nu62 = N.detects 57 (3 , refl)

    right : T.∥ Bracket.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth 54) ∣ η₆₀ ∘∙ ν₆₁ ∣₂ (1π' 64))

    zero : ∣ sq ∘∙ η₆₀ ∣₂ ≡ 1π' 61
    zero = cong (ST.map (_∘∙ η₆₀)) (sym KappaNuSphere.square)
      ∙ sym (EtaSuspensionBridge.at-stable FourteenStable.σ²)
      ∙ cong (fst (fst (B.stabilize 29))) FifteenEtaSquare.vanishes
      ∙ pres1 (snd (B.stabilize 29))

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₃; X₀; o₀; module B₀; module D₀; module B₁; module D₁; X₂; o₂; module B₂; module C₂; X₃; o₃;
     module B₃; module D₃; module R₃′; h₁)
  a₃ = ∣ o₃ (9 , tt) ∣₂
  p = B₀.S.projection ∘∙ B₁.S.projection
  down : (S₊∙ 65 →∙ X₃) → S₊∙ 65 →∙ X₀
  down v = p ∘∙ (B₂.S.projection ∘∙ v)
  Detected = Σ[ v ∈ (S₊∙ 65 →∙ X₃) ] Read.At.Reads 63 v a₃ × Bracket.InBracket ∣ down v ∣₂

  private
    module A = StableHopfReadings.Over.FirstSigma t σ₄₆
    module H = StableHopfReadings.Over.SecondSigma t σ₅₃ using (module B; lifts)
    module M = D₃.Single (9 , tt) tt using (onto)

    abstract
      bottom : A.A.Reads (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
      bottom e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

    module Given (u : S₊∙ 60 →∙ X₂) (nz : H.B.Reads u ∣ o₂ (6 , tt) ∣₂)
      (e : p ∘∙ u ≡ sq) where
      module J = Toda.Triple u η₆₀ ν₆₁ using (Left; Right; coextension; extension; value)
      module K = TodaPostcomposition.Along p u sq e η₆₀ ν₆₁ using (post)
      module W = TodaPostcomposition.Along u (idfun∙ (S₊∙ 60)) u (∘∙-idˡ u) η₆₀ ν₆₁ using (same)
      abstract
        left : T.∥ J.Left ∥₁
        left = Iso.fun ST.PathIdTrunc₀Iso (D₁.vacant 60 tt _ (D₀.vacant 60 tt _
          (cong ∣_∣₂ (sym (∘∙-assoc B₀.S.projection B₁.S.projection (u ∘∙ η₆₀))
            ∙ sym (∘∙-assoc p u η₆₀) ∙ cong (_∘∙ η₆₀) e) ∙ zero)))

        witness : (l : J.Left) (r : J.Right) → T.∥ Detected ∥₁
        witness l r = T.rec T.squash₁ (λ { (v , z) → T.map
          (λ { ((w , a) , _) → w ,
            R.Given.reads o₂ u eta60 nu62 nz (o₃ (9 , tt)) (R₃′.incidence (snd t₃) (9 , tt)) l r w
              (a ∙ cong (J.extension l ∘∙_) (W.same r)) ,
            subst (λ q → Bracket.InBracket ∣ p ∘∙ q ∣₂) (sym a) (K.post l r) })
          (LiftRepresentatives.Along.realize 64 B₂.S.projection
            (J.extension l ∘∙ J.coextension r) v z) }) (C₂.all 64 tt (J.value l r))

        represent : T.∥ Detected ∥₁
        represent = T.rec2 T.squash₁ witness left right

  abstract
    represent : T.∥ Detected ∥₁
    represent = T.rec T.squash₁ (λ { (v , nz , e) → T.rec T.squash₁
      (λ { (u , live , a) → Given.represent u live
        (∘∙-assoc B₀.S.projection B₁.S.projection u ∙ cong (B₀.S.projection ∘∙_) a
          ∙ sym (∘∙-assoc B₀.S.projection v σ₅₃) ∙ cong (_∘∙ σ₅₃) (e ∙ ∘∙-idʳ σ₄₆)) })
      (H.lifts sigma53 v nz) }) (A.lifts sigma46 (idfun∙ X₀) bottom)

    mono : isInjective (B₃.proj 63)
    mono = T.rec (isPropIsInjective (B₃.proj 63))
      (λ { (v , nz , _) → D₃.injects 63 (M.onto ∣ v ∣₂ nz) }) represent
