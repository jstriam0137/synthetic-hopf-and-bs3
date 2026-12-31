{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RhoDetection where

-- A Toda value in the indicated bracket cannot have Adams filtration five.
import RelativeAdams
import RhoCertificates
import RhoFiltration
import RhoProjection
import TodaExtension

module Extension where
  -- Lift any chosen extension over C(2σ) to the first Adams stage.
  -- Its restriction reads Sq⁸ and the lifted extension reads Sq¹⁶.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (suc)
  open import Cubical.Data.Nat.Order using (<→≢)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
  open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
  open import BinaryTowerLES using (V; module Op)
  open import StableProfiles using (P1)
  open import StableTower using (T₁₂)
  open import StableAugmentation using (module Origin)
  import HopfReader
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import Cubical.Relation.Nullary using (¬_)
  import AdamsDoubleReadout as Read
  import StableTimeline
  import StableHopfReadings
  import FourteenDoubles
  import LiftRepresentatives
  import EtaStarObservations
  import EtaStarCone
  import ConeRecovery
  import FourCell
  open ST using (∣_∣₂)

  module At (t : T₁₂) (σ₄₆ : S₊∙ 53 →∙ S₊∙ 46) (σ₅₃ : S₊∙ 60 →∙ S₊∙ 53)
    (h : S₊∙ 60 →∙ S₊∙ 60) (sigma46 : HopfReader.At.Detects 46 8 53 σ₄₆)
    (sigma53 : HopfReader.At.Detects 53 8 60 σ₅₃) where
    open StableTimeline.Over t using (X₀; o₀; module B₀; X₁; o₁; module B₁; X₂)
    p = B₀.S.projection
    q = B₁.S.projection
    g = σ₅₃ ∘∙ EtaStarCone.two
    module E = EtaStarCone.Level.At σ₄₆ σ₅₃ h
    module C = ConeRecovery.For g using (module C; Presentation; present)
    module Ext (u : S₊∙ 53 →∙ X₁) = EtaStarCone.Level.At u σ₅₃ h

    module AtLeft (l : E.Left) where
      Data = Σ[ u ∈ (S₊∙ 53 →∙ X₁) ] Σ[ k ∈ Ext.Left u ]
        (p ∘∙ Ext.extension u k ≡ E.extension l) × (p ∘∙ u ≡ σ₄₆)
        × Read.At.Reads 51 u ∣ o₁ (3 , tt) ∣₂
        × (¬ (coHomFun∙ 61 (Ext.extension u k) ∣ o₁ (4 , tt) ∣₂ ≡ 0ₕ∙ _))
      module A = StableHopfReadings.Over.FirstSigma t σ₄₆ using (reads; module A)
      module B = StableHopfReadings.Over.SecondSigma t σ₅₃ using (reads)
      module D = FourteenDoubles.Over t using (step₂; invisible₃)
      private module M = EtaStarObservations.At o₁ using (module For)
      module Raise (l : E.Left) = Coordinates {L = B₀.E.coordinates} o₀ (E.extension l)
      off = Initial.other-degree

      abstract
        bottom : A.A.Reads (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
        bottom e = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ e)

        clear : (l : E.Left) → Raise.CoordinateZero l
        clear l (0 , tt) = FourCell.At.gap g 45
          (off 59 44 (<→≢ (14 , refl))) (off 52 45 (<→≢ (6 , refl)))
          ∣ o₀ (0 , tt) ∘∙ E.extension l ∣₂
        clear l (suc _ , ())

      module With (u : S₊∙ 53 →∙ X₁) (e : p ∘∙ u ≡ σ₄₆) where
        module K = Ext.Character u B₁.S.q using (Obstruction)
        module L = LiftRepresentatives.Along 59 q (u ∘∙ σ₅₃) using (realize)
        nz = A.reads sigma46 (idfun∙ X₀) bottom u (e ∙ sym (∘∙-idʳ σ₄₆))

        abstract
          fails : K.Obstruction
          fails x eq order = T.rec Empty.isProp⊥ (λ { ((v , r) , a) →
            T.rec Empty.isProp⊥ (λ { (w , live , d) →
              live (D.invisible₃ ∣ w ∣₂ (d ∙ cong (Op.twice (V 59 X₂)) a ∙ order)) })
              (D.step₂ v (B.reads sigma53 u nz v r)) }) (L.realize x eq)

          live : (k : Ext.Left u) → ¬ (coHomFun∙ 61 (Ext.extension u k) ∣ o₁ (4 , tt) ∣₂ ≡ 0ₕ∙ _)
          live k eq = M.For.nonzero u σ₅₃ h fails k
            (cong (coHomFun∙ 61 (Ext.extension u k)) (Read.Component.reads P1 44 X₁ o₁ (4 , tt)) ∙ eq)

      abstract
        restrict : (u : S₊∙ 53 →∙ X₁) (k : u ∘∙ g ≡ const∙ _ _)
          (l : E.Left) → p ∘∙ C.C.specified-extension u k ≡ E.extension l → p ∘∙ u ≡ σ₄₆
        restrict u k l square = cong (p ∘∙_) (sym (C.C.specified-extension-codomain u k))
          ∙ sym (∘∙-assoc p (C.C.specified-extension u k) C.C.quotient)
          ∙ cong (_∘∙ C.C.quotient) square ∙ E.extends l

        read : (v : C.C.Cofiber →∙ X₁) → p ∘∙ v ≡ E.extension l → C.Presentation v → Data
        read v z (u , k , a) = u , k , b , e , With.nz u e , With.live u e k
          where
          b : p ∘∙ Ext.extension u k ≡ E.extension l
          b = cong (p ∘∙_) a ∙ z
          e : p ∘∙ u ≡ σ₄₆
          e = restrict u k l b

        exists : T.∥ Data ∥₁
        exists = T.map (λ { (v , z) → read v z (C.present v) }) (Raise.merely-lift l (clear l))

module Obstruction where
  -- The marked 61-class doubles along the relative tower. Since the
  -- first two projections inject in this degree and the third kernel
  -- is invisible, no lift of −120z can have filtration five.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (-π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import BinaryTowerLES using (V)
  open RhoCertificates.Relative
  open RhoFiltration.Layers using (Start; T₄)
  import DoubleMarks
  import BinaryCoordinate
  open ST using (∣_∣₂)

  module Over (x : Start) (t : T₄ x) where
    open RhoFiltration.Layers.Over x t
    open RhoFiltration.Doubling.Over x t
    G = V 60 X₁
    private module H = DoubleMarks.At 59 {G} using (module A; Mark; step)
    module N = BinaryCoordinate.Positive 59 P4 41 X₄ o₄ (o₄ (4 , tt)) (D₄.null (4 , tt))
      using (double; next)
    f₂ = B₁.proj 60
    f₃ = compGroupHom (B₂.proj 60) f₂
    f₄ = compGroupHom (B₃.proj 60) f₃
    f₅ = compGroupHom (B₄.proj 60) f₄

    module At (mono : isInjective (B₂.proj 60)) where
      private
        abstract
          ker : (v : fst (V 60 X₄)) → isInKer f₄ v → isInKer L₄.r v
          ker v p = invisible₄ v (mono _ (D₁.vacant 60 tt _ p))

          mark : (z : S₊∙ 61 →∙ X₁) → H.A.Reads z a₁ → H.Mark {X₄} f₄ a₄ 3 ∣ z ∣₂
          mark z nz = H.step {X₃} {X₄} (B₃.proj 60) f₃ a₃ a₄ step₃ 2 ∣ z ∣₂
            (H.step {X₂} {X₃} (B₂.proj 60) f₂ a₂ a₃ step₂ 1 ∣ z ∣₂
              (H.step {X₁} {X₂} f₂ idGroupHom a₁ a₂ step₁ 0 ∣ z ∣₂ T.∣ z , nz , refl ∣₁))

        module Test = RelativeAdams.OddMultiple.At f₄ L₄.r ker N.double using (read)

      abstract
        obstruction : (z : S₊∙ 61 →∙ X₁) → H.A.Reads z a₁ → (y : fst (V 60 (B₄.Y))) →
          ¬ (pos 120 ℤ[ G ]· ∣ z ∣₂ ≡ -π' 60 (fst f₅ y))
        obstruction z nz y h = T.rec Empty.isProp⊥ (λ { (v , live , d) →
          live (Test.read 3 7 ∣ z ∣₂ ∣ v ∣₂ (fst (B₄.proj 60) y) d h (N.next y)) }) (mark z nz)

module Shuffle where
  -- The cofiber shuffle carries a Toda value to the negative degree
  -- multiple of the corresponding coextension.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (-π'; π'∘∙Hom)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import BinaryTowerLES using (V)
  open import HigherStems.ScalarComposition using (degree)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  import CofiberBracketShuffle
  open ST using (∣_∣₂)

  module At {X : Pointed₀} (u : S₊∙ 53 →∙ X) (g : S₊∙ 60 →∙ S₊∙ 53)
    (m : ℕ) (k : u ∘∙ g ≡ const∙ _ _) where
    h = degree 59 m
    module A = TodaExtension.Reading.At u g h k
    module S = CofiberBracketShuffle.At u g h
    open A using (j; z; module R)

    abstract
      shuffle : isConnected 3 (typ A.A.Cofiber) → (r : R.Right) →
        pos m ℤ[ V 60 A.A.Cofiber ]· ∣ z ∣₂ ≡ -π' 60 (fst (π'∘∙Hom 60 j) (R.value k r))
      shuffle c r = sym (suspended-source-degree 59 m z) ∙ S.shuffle c k r

module Relative where
  -- The cofiber shuffle contradicts the marked relative filtration.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (-π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (isInIm; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import HigherStems.ScalarComposition using (degree)
  open import BinaryTowerLES using (V)
  import HopfReader
  import StableTower as U
  module R = RhoFiltration.Layers
  module Cap = RhoProjection.SphereLayers using (exists₂)
  module A = RhoFiltration.Augmentation
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open ST using (∣_∣₂)

  module At (t : U.T₁) (u : S₊∙ 53 →∙ A.X)
    (nz : ¬ (coHomFun∙ 53 u ∣ A.Source.o t (3 , tt) ∣₂ ≡ 0ₕ∙ _))
    (a : S₊∙ 60 →∙ S₊∙ 53) (η : S₊∙ 61 →∙ S₊∙ 60)
    (s : HopfReader.At.Detects 54 8 61 (suspMap 59 a))
    (e : HopfReader.At.Detects 61 2 62 (suspMap 60 η)) where
    private
      module F = RhoProjection.Geometry.At u a η (degree 59 120)
        using (module A; module C; module E; module L; module Mark; J; clear-eta; lift-eta)
      module Cone = RhoFiltration.FirstLayer.For t u nz using (module On)
    module M = F.Mark ∣ A.Source.o t (3 , tt) ∣₂ nz using (exists)

    module Given (k : F.E.Left)
      (live : ¬ (coHomFun∙ 61 (F.E.extension k) ∣ A.Source.o t (4 , tt) ∣₂ ≡ 0ₕ∙ _))
      (right : T.∥ F.E.g ∘∙ η ≡ const∙ _ _ ∥₁)
      (last : T.∥ F.A.Right ∥₁) where
      module S = Shuffle.At u F.E.g 120 k using (shuffle)
      module L = F.L k using (z; j; w; detect; module R)
      open L using (z; j; w)

      module On (v : A.B.Realization) (d : (i : A.B.B.Idx) → Cone.On.Null v i) where
        module P = Cone.On.Over v d using (o; ready; presented; sixteen)
        x : R.Start
        x = F.C.Cofiber , P.o , P.ready , P.presented

        abstract
          seen : ¬ (coHomFun∙ 61 z ∣ P.o (4 , tt) ∣₂ ≡ 0ₕ∙ _)
          seen = L.detect ℤ/2 61 (P.o (4 , tt)) (λ h → live
            (cong (coHomFun∙ 61 w) (sym P.sixteen)
              ∙ Exact.Functor.compose ℤ/2 61 w j ∣ P.o (4 , tt) ∣₂ ∙ h))

        module Over (r : R.T₄ x) where
          module B = R.Over x r using (module B₂)
          private module D = Obstruction.Over x r using (f₅; module At)

          abstract
            mono : isInjective (B.B₂.proj 60)
            mono = T.rec (isPropIsInjective (B.B₂.proj 60)) (λ c →
              T.rec (isPropIsInjective (B.B₂.proj 60)) (λ { (i , hit) →
                T.rec (isPropIsInjective (B.B₂.proj 60)) (λ q →
                  RhoProjection.Independence.Over.At.Given.mono x r (suspMap 59 a) (suspMap 60 η) s e F.J c i hit
                    z seen (F.clear-eta k right) (F.A.coextension q) (cong ∣_∣₂ (F.lift-eta q)))
                  last }) M.exists) Cap.exists₂

            exclude : (b : L.R.Right) →
              ¬ isInIm D.f₅ (fst (π'∘∙Hom 60 j) (L.R.value k b))
            exclude b witness = T.rec Empty.isProp⊥ (λ { (y , eq) → D.At.obstruction mono z seen y
              (S.shuffle (isConnectedSubtr 3 43 (fst P.ready)) b ∙ cong (-π' 60) (sym eq)) }) witness

module Sphere where
  -- With the two sphere products supplied, every Toda value has
  -- nonzero sixteenth multiple after projection to the binary summand.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import HigherStems.ScalarComposition using (degree)
  open import BinaryTowerLES using (V)
  open import StableTower using (T₁₂)
  import StableTimeline
  module R = RhoFiltration.Layers
  module A = RhoFiltration.Augmentation
  import HopfReader
  import TodaPostcomposition
  import EtaStarCone
  open ST using (∣_∣₂)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (t₁; X₀; module B₀; module D₀; X₁; o₁; module B₁; module B₂; module B₃; module B₄; X₅)
    V₀ = V 60 X₀
    V₅ = V 60 X₅
    to-one : fst V₅ → fst (V 60 X₁)
    to-one y = fst (B₁.proj 60) (fst (B₂.proj 60) (fst (B₃.proj 60) (fst (B₄.proj 60) y)))
    down : fst V₅ → fst V₀
    down y = fst (B₀.proj 60) (to-one y)
    p = B₀.S.projection
    h : S₊∙ 60 →∙ S₊∙ 60
    h = degree 59 120

    module At (σ : S₊∙ 53 →∙ X₀) (a : S₊∙ 60 →∙ S₊∙ 53) (η : S₊∙ 61 →∙ S₊∙ 60)
      (s₁ : HopfReader.At.Detects 46 8 53 σ) (s₂ : HopfReader.At.Detects 53 8 60 a)
      (s₃ : HopfReader.At.Detects 54 8 61 (suspMap 59 a))
      (e : HopfReader.At.Detects 61 2 62 (suspMap 60 η))
      (clear : ∣ σ ∘∙ (a ∘∙ η) ∣₂ ≡ 1π' 61)
      (null : T.∥ (a ∘∙ EtaStarCone.two) ∘∙ η ≡ const∙ _ _ ∥₁) where
      module L = Extension.At t σ a h s₁ s₂ using (module E; module Ext)
      module E = L.E

      module Given (l : E.Left) (b : E.Right) where
        value : fst V₀
        value = E.Bracket.value l b
        module M = Extension.At.AtLeft t σ a h s₁ s₂ l using (exists)

        private
          module With (u : S₊∙ 53 →∙ X₁) (k : L.Ext.Left u)
            (sq : p ∘∙ L.Ext.extension u k ≡ E.extension l)
            (tri : p ∘∙ u ≡ σ)
            (nz : ¬ (coHomFun∙ 53 u ∣ o₁ (3 , tt) ∣₂ ≡ 0ₕ∙ _))
            (live : ¬ (coHomFun∙ 61 (L.Ext.extension u k) ∣ o₁ (4 , tt) ∣₂ ≡ 0ₕ∙ _)) where
            module F = RhoProjection.Geometry.At u a η h using (module A)
            module C = RhoProjection.Geometry.At.L u a η h k using (module R; j; w)
            j = C.j

            abstract
              last : T.∥ F.A.Right ∥₁
              last = Iso.fun ST.PathIdTrunc₀Iso (D₀.vacant 60 tt ∣ u ∘∙ (a ∘∙ η) ∣₂
                (cong ∣_∣₂ (sym (∘∙-assoc p u (a ∘∙ η)) ∙ cong (_∘∙ (a ∘∙ η)) tri) ∙ clear))

              post : fst (B₀.proj 60) (C.R.value k b) ≡ value
              post = cong ∣_∣₂ (sym (∘∙-assoc p C.w (C.R.coextension b))
                ∙ cong₂ _∘∙_ sq (sym (TodaPostcomposition.Along.same p u σ tri E.g h b)))

              compare : (y : fst V₅) → down y ≡ value → to-one y ≡ C.R.value k b
              compare y h = isInjective→isMono (B₀.proj 60) (D₀.vacant 60 tt)
                {x = to-one y} {y = C.R.value k b} (h ∙ sym post)

            module Cone = RhoFiltration.FirstLayer.For t₁ u nz using (module On)

            module Along (v : A.B.Realization) (d : (i : A.B.B.Idx) → Cone.On.Null v i) where
              module O = Relative.At.Given.On t₁ u nz a η s₃ e k live null last v d using (x)

              abstract
                reject : (y : fst V₅) → down y ≡ value → (r : R.T₄ O.x) → Empty.⊥
                reject y h r = Relative.At.Given.On.Over.exclude t₁ u nz a η s₃ e k live null last v d r b
                  (T.map (λ { (z , l) → z , l ∙ cong (fst (π'∘∙Hom 60 j)) (compare y h) })
                    (RhoFiltration.Comparison.Over.carry t O.x r j y))

                impossible : (y : fst V₅) → down y ≡ value → Empty.⊥
                impossible y h = T.rec Empty.isProp⊥ (reject y h) (R.exists₄ O.x)

            abstract
              excludes : (y : fst V₅) → down y ≡ value → Empty.⊥
              excludes y h = T.rec Empty.isProp⊥ (λ v → T.rec Empty.isProp⊥
                (λ d → Along.impossible v d y h) (Cone.On.exists v)) A.exists

        abstract
          excludes : (y : fst V₅) → ¬ (down y ≡ value)
          excludes y h = T.rec Empty.isProp⊥
            (λ { (u , k , sq , tri , nz , live) → With.excludes u k sq tri nz live y h }) M.exists
