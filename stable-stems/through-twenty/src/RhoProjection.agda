{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoProjection where

-- The two degree-62 observations separated by projection to S⁵⁴.
import RelativeAdams
import RhoCertificates
import RhoFiltration
import TodaExtension

module SphereLayers where
  -- The two relevant Adams layers on the projecting sphere S⁵⁴.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; inj-m+; snotz)
  open import Cubical.Data.Nat.Order
  open import Cubical.Data.Fin.Base using (fzero)
  open import Cubical.Data.List using ([]; _∷_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
  open import FiniteTowerSpaces using (sphere)
  open import SteenrodChains
  open import SteenrodBasisCoverage
  open import AdamsStage
  open import AdamsTerms using (H; module At)
  open RhoCertificates.Sphere
  open RhoCertificates.SphereCheck using (h0) renaming (module C0 to Check)
  import AdamsAdvance as Advance
  import BinaryLine as Line
  open IsGroupHom

  open import AdamsAugmentation using (module TwoValues)

  module Origin where
    X = S₊∙ 54
    module S = Sphere.Top 54
    o : Spots P0 53 X
    o (zero , _) = S.gen

    module B = State P0 53 X o
    module E = B.E
    module F = B.From P0 R0
    module C = Advance.Certificate 10 P0 P0 P1 R0 R1 Check.start h0

    private
      x = E.fundamental 0
      module L = Line.ByGenerators (E.strand 0) x

      sent : fst (B.read 0) x ≡ S.generator
      sent = cong (fst (B.read 0)) (E.reads fzero)
        ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 54) refl)

      bottom : (t : Key) → Basic P0 0 t → L.L.Span (E.term 0 t)
      bottom (zero # []) h = T.∣ inr (At.retract E.L 53 x) ∣₁
      bottom (zero # (a ∷ w)) ((_ , p) , s , _) = Empty.rec
        (¬-<-zero (subst (0 <_) p (<≤-trans s ≤SumLeft)))
      bottom (suc i # w) ((r , _) , _) = Empty.rec (¬-<-zero (pred-≤-pred r))

      top : isSurjective (B.read 0)
      top z = choose-value (TwoValues.cases 54 z)
        where
        choose-value : (z ≡ 0ₕ∙ 54) ⊎ (z ≡ S.generator) →
          Cubical.Algebra.Group.Morphisms.isInIm (B.read 0) z
        choose-value (inl p) = T.∣ 0ₕ∙ _ , pres1 (snd (B.read 0)) ∙ sym p ∣₁
        choose-value (inr p) = T.∣ x , sent ∙ sym p ∣₁

      other : (u : ℕ) (z : coHomRed (54 + suc u) ℤ/2 X) → z ≡ 0ₕ∙ _
      other u = Initial.Initial.other-degree 53 (53 + suc u) (λ p → snotz (inj-m+ {m = 54} p))

      full : (u : ℕ) → u ≤ 10 → isSurjective (B.read u)
      full zero _ = top
      full (suc u) _ z = T.∣ 0ₕ∙ _ , pres1 (snd (B.read (suc u))) ∙ sym (other u z) ∣₁

    abstract
      ready : B.Ready 10
      ready = sphereConnected 54 , sphere 54 , full ,
        L.L.mono (B.read 0) (L.spans (E.AtDegree.InRange.generate zero (52 , refl)) bottom)
          (λ p → S.nonzero (sym sent ∙ p))

      presented : F.Presented 10
      presented zero p h = Empty.rec (¬-<-zero p)
      presented (suc u) p h = trivGroupHom , (λ { (i # w) a → refl }) ,
        λ z → (λ _ → refl) , λ _ → other u _

      positive : C.Complete
      positive u p h (suc i # []) ((v , e) , a) = Empty.rec (¬-<-zero (pred-≤-pred v))
      positive u p h (zero # []) ((v , e) , a) = Empty.rec (¬-<-zero
        (subst (0 <_) (sym e) (≤-trans p ≤-refl)))
      positive u p h (i # (j ∷ w)) a =
        covers P0 10 Check.positive (holds Check.contract) u h (i # (j ∷ w)) a

  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import AdamsExtension using (Stage; module Extend)
  open import SteenrodBasisCoverage using (holds)
  import AdamsAdvance as Proof
  open RhoCertificates.SphereCheck

  T₀ = Cubical.Data.Unit.Unit

  x₀ : T₀ → Stage 10 53 P0 P0 R0
  x₀ _ = Origin.X , Origin.o , Origin.ready , Origin.presented

  exists₀ : T.∥ T₀ ∥₁
  exists₀ = T.∣ tt ∣₁

  module Step₁ = Extend 10 52 P0 P0 P1 R0 R1 C0.start h0
    tt (holds C0.cycles) Origin.positive
    (43 , refl) (42 , refl) (41 , refl) using (Choice; exists; next; module M)

  T₁ = Σ[ t ∈ T₀ ] Step₁.Choice (x₀ t)

  x₁ : T₁ → Stage 10 52 P0 P1 R1
  x₁ t = Step₁.next (x₀ (fst t)) (snd t)

  abstract
    exists₁ : T.∥ T₁ ∥₁
    exists₁ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₁.exists (x₀ t))) exists₀

  module Step₂ = Extend 10 51 P0 P1 P2 R1 R2 h0 h1
    tt (holds C1.cycles) (Proof.Certificate.by-check 10 P0 P1 P2 R1 R2 h0 h1 C1.contract)
    (42 , refl) (41 , refl) (40 , refl) using (Choice; exists; next; module M)

  T₂ = Σ[ t ∈ T₁ ] Step₂.Choice (x₁ t)

  x₂ : T₂ → Stage 10 51 P1 P2 R2
  x₂ t = Step₂.next (x₁ (fst t)) (snd t)

  abstract
    exists₂ : T.∥ T₂ ∥₁
    exists₂ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₂.exists (x₁ t))) exists₁

module Product where
  -- The σ η product is seen on the second layer of S⁵⁴.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.Data.Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open RhoCertificates.Sphere
  open SphereLayers
  open import BinaryTowerLES using (module Observation)
  import ObservationExact
  import HopfReader
  import HopfRow
  import AdamsDoubleReadout as Read
  open ST using (∣_∣₂)

  module Over (t : T₂) where
    t₁ = fst t
    open Origin renaming (X to X₀; o to o₀)
    X₁ = fst (x₁ t₁)
    o₁ = fst (snd (x₁ t₁))
    X₂ = fst (x₂ t)
    o₂ = fst (snd (x₂ t))
    module B₀ = Observation P0 53 X₀ o₀
    module B₁ = Observation P1 52 X₁ o₁
    module D₀ = ObservationExact.At P0 53 X₀ o₀
    module R₁ = Step₁.M.B (x₀ (fst t₁)) using (incidence)
    module R₂ = Step₂.M.B (x₁ t₁) using (incidence)
    p = B₀.S.projection
    q = B₁.S.projection
    a = ∣ o₁ (3 , tt) ∣₂
    b = ∣ o₂ (5 , tt) ∣₂

    module At (σ : S₊∙ 61 →∙ X₀) (η : S₊∙ 62 →∙ S₊∙ 61)
      (s : HopfReader.At.Detects 54 8 61 σ) (e : HopfReader.At.Detects 61 2 62 η) where
      private
        module First = HopfRow.Step.AtMap.Given P0 52 X₀ o₀ (0 , tt) 8 8 (R1 3)
          σ a (6 , refl) refl tt refl (R₁.incidence (snd t₁) (3 , tt)) using (lifts)
        module Next = HopfRow.Step.AtMap.Given P1 51 X₁ o₁ (3 , tt) 10 2 (R2 5)
          η b (0 , refl) refl tt refl (R₂.incidence (snd t) (5 , tt)) using (reads)

        abstract
          bottom : Read.At.Reads 52 (idfun∙ X₀) ∣ o₀ (0 , tt) ∣₂
          bottom r = Origin.S.nonzero (sym (cong ∣_∣₂ (∘∙-idˡ Origin.S.gen)) ∙ r)

          match : (v : S₊∙ 62 →∙ X₂) → ∣ p ∘∙ (q ∘∙ v) ∣₂ ≡ ∣ σ ∘∙ η ∣₂ →
            (u : S₊∙ 61 →∙ X₁) → p ∘∙ u ≡ idfun∙ X₀ ∘∙ σ → ∣ q ∘∙ v ∣₂ ≡ ∣ u ∘∙ η ∣₂
          match v r u h = isInjective→isMono (B₀.proj 61) (D₀.vacant 61 tt)
            (r ∙ cong ∣_∣₂ (cong (_∘∙ η) (sym (∘∙-idʳ σ) ∙ sym h) ∙ ∘∙-assoc p u η))

      abstract
        hit : (v : S₊∙ 62 →∙ X₂) → ∣ p ∘∙ (q ∘∙ v) ∣₂ ≡ ∣ σ ∘∙ η ∣₂ →
          ¬ (coHomFun∙ 62 v b ≡ 0ₕ∙ _)
        hit v r zero = T.rec (Cubical.Data.Empty.isProp⊥) (λ { (u , nz , h) →
          T.rec Cubical.Data.Empty.isProp⊥ (λ k → Next.reads e u nz v k zero)
            (Iso.fun ST.PathIdTrunc₀Iso (match v r u h)) }) (First.lifts s (idfun∙ X₀) bottom)

module Projection where
  -- Compare the two relative layers with the Adams filtration of the
  -- projecting sphere. Any lift above σ η must hit a second-layer axis.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import BinaryTowerLES using (V)
  open RhoCertificates.Relative
  open RhoFiltration.Layers using (Start; T₄; x₂)
  module Q = RhoCertificates.Sphere using (P1)
  module Compare = RelativeAdams.StageMap using (module Over)
  import HopfReader
  open ST using (∣_∣₂)

  module Over (x : Start) (t : T₄ x) (c : SphereLayers.T₂) where
    open RhoFiltration.Layers.Over x t
    module A = Product.Over c
    p = B₁.S.projection
    q = B₂.S.projection
    module First = Compare.Over P1 44 X₁ o₁ 19 (fst (snd (snd x))) using (module To)
    module Link = First.To Q.P1 52 A.X₁ A.o₁ using (module Along; Inside)
    module Second = Compare.Over P2 43 X₂ o₂ 19 (fst (snd (snd (x₂ x t₂)))) using (zero)

    private
      inside : Link.Inside
      inside (0 , tt) = 9 , (10 , refl) , refl
      inside (1 , tt) = 10 , (9 , refl) , refl
      inside (2 , tt) = 12 , (7 , refl) , refl
      inside (3 , tt) = 16 , (3 , refl) , refl
      inside (suc (suc (suc (suc _))) , ())

    module At (σ : S₊∙ 61 →∙ S₊∙ 54) (η : S₊∙ 62 →∙ S₊∙ 61)
      (s : HopfReader.At.Detects 54 8 61 σ) (e : HopfReader.At.Detects 61 2 62 η)
      (J : X₁ →∙ S₊∙ 54) (i : X₁ →∙ A.X₁) (a : A.p ∘∙ i ≡ J) where
      module L = Link.Along i
      module R = A.At σ η s e
      project = compGroupHom (B₁.proj 61) (π'∘∙Hom 61 J)
      read = B₂.F.A→B 61

      private
        module With (j : X₂ →∙ A.X₂) (r : A.q ∘∙ j ≡ i ∘∙ p) where
          abstract
            avoid : (v : fst (V 61 X₃)) →
              ¬ (fst project (fst (B₂.proj 61) v) ≡ ∣ σ ∘∙ η ∣₂)
            avoid = ST.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → Empty.isProp⊥))
              λ v h → R.hit (j ∘∙ (q ∘∙ v))
                (cong ∣_∣₂ (cong (A.p ∘∙_) (sym (∘∙-assoc A.q j (q ∘∙ v))
                  ∙ cong (_∘∙ (q ∘∙ v)) r ∙ ∘∙-assoc i p (q ∘∙ v))
                  ∙ sym (∘∙-assoc A.p i (p ∘∙ (q ∘∙ v))) ∙ cong (_∘∙ (p ∘∙ (q ∘∙ v))) a) ∙ h)
                (cong ∣_∣₂ (sym (∘∙-assoc (A.o₂ (5 , tt)) j (q ∘∙ v))
                  ∙ sym (∘∙-assoc (A.o₂ (5 , tt) ∘∙ j) q v))
                  ∙ cong (ST.map (_∘∙ v)) (Second.zero 18 (1 , refl) ∣ A.o₂ (5 , tt) ∘∙ j ∣₂)
                  ∙ cong ∣_∣₂ (constantPointed≡ _ (funExt λ _ → refl)))

      abstract
        nonzero : (y : fst (V 61 X₂)) → fst project y ≡ ∣ σ ∘∙ η ∣₂ → ¬ isInKer read y
        nonzero y h z = T.rec Empty.isProp⊥ (λ { (j , r) → T.rec Empty.isProp⊥
          (λ { (v , k) → With.avoid j r v (cong (fst project) k ∙ h) })
          (B₂.F.Ker-A→B⊂Im-fib→A 61 y z) }) (L.lift inside)

module Independence where
  -- The two relative tests in degree 62 are independent. One is hit
  -- by zη and the other is forced by the projection to ση on S⁵⁴.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import BinaryTowerLES using (V)
  open RhoCertificates.Relative
  open RhoFiltration.Layers using (Start; T₄)
  open import TowerPrimary using (capacity)
  import LayerOrder
  module Pair = RelativeAdams.TwoDirections using (module At)
  import HopfReader
  import HopfRow
  import AdamsDoubleReadout as Read
  open ST using (∣_∣₂)
  open IsGroupHom

  module Over (x : Start) (t : T₄ x) where
    open RhoFiltration.Layers.Over x t
    a = ∣ o₁ (4 , tt) ∣₂
    b = ∣ o₂ (8 , tt) ∣₂
    module A = Read.At 59
    module B = Read.At 60
    module R = C₂.Axis (8 , tt)
    module D = D₂.I.Axis (8 , tt) using (r)
    f = B₂.F.A→B 61

    private
      abstract
        hit : (v : S₊∙ 62 →∙ X₂) → B.Reads v b → ¬ isInKer f ∣ v ∣₂
        hit v nz e = nz (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
          ∙ cong (fst D.r) e ∙ pres1 (snd D.r))

    module At (σ : S₊∙ 61 →∙ S₊∙ 54) (η : S₊∙ 62 →∙ S₊∙ 61)
      (s : HopfReader.At.Detects 54 8 61 σ) (e : HopfReader.At.Detects 61 2 62 η)
      (J : X₁ →∙ S₊∙ 54) (c : SphereLayers.T₂) where
      module Cap = Projection.Over x t c using (module A; module At)
      module Readη = HopfRow.Step.AtMap.Given P1 43 X₁ o₁ (4 , tt) 18 2 (R2 8)
        η b (0 , refl) refl tt refl (R₂′.incidence t₂ (8 , tt)) using (lifts)

      module Given (i : X₁ →∙ Cap.A.X₁) (j : Cap.A.p ∘∙ i ≡ J) where
        module L = Cap.At σ η s e J i j
        module Size = LayerOrder.At P2 43 61 using (bound)

        abstract
          mono : (z : S₊∙ 61 →∙ X₁) → A.Reads z a →
            ∣ J ∘∙ (z ∘∙ η) ∣₂ ≡ 1π' 62 →
            (y : S₊∙ 62 →∙ X₁) → ∣ J ∘∙ y ∣₂ ≡ ∣ σ ∘∙ η ∣₂ →
            isInjective (B₂.proj 60)
          mono z nz clear y r = T.rec (isPropIsInjective (B₂.proj 60)) (λ { (v , live , d) →
            T.rec (isPropIsInjective (B₂.proj 60)) (λ { (w , l) → D₂.injects 60
              (Pair.At.onto f L.project ∣ v ∣₂ (cong (fst (π'∘∙Hom 61 J)) (cong ∣_∣₂ d) ∙ clear)
                (hit v live) w (λ a e → L.nonzero a (e ∙ cong (fst (π'∘∙Hom 61 J)) l ∙ r))
                (capacity Size.bound)) }) (C₁.all 61 tt ∣ y ∣₂) })
            (Readη.lifts e z nz)

module Geometry where
  -- The two coextensions entering the relative filtration. Their
  -- projections are E(2σ) and E(ση), respectively.
  open import Cubical.Foundations.Prelude hiding (J)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open import HopfLiftDesuspension using (suspend-composite-at)
  import EtaStarCone
  import Toda
  open ST using (∣_∣₂)
  open IsGroupHom

  module At {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
    (η : S₊∙ 61 →∙ S₊∙ 60) (h : S₊∙ 60 →∙ S₊∙ 60) where
    module E = EtaStarCone.Level.At u a h
    module L (k : E.Left) = TodaExtension.Reading.At u E.g h k

    open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
    module C = PointedArrow u
    module A = Toda.Triple C.quotient u (a ∘∙ η)
    J = A.projection
    module LiftJ = Coordinates {L = SphereLayers.Origin.E.coordinates} SphereLayers.Origin.o J
      using (CoordinateZero; LiftData; merely-lift)

    module Mark (v : coHomRed 53 ℤ/2 X) (nz : ¬ (coHomFun∙ 53 u v ≡ 0ₕ∙ _)) where
      module Restrict = RhoFiltration.Attachment.At u v nz using (mono)
      private
        module F = Exact.Functor ℤ/2 54
        abstract
          clear : LiftJ.CoordinateZero
          clear (0 , tt) = Restrict.mono 52 _
            (F.compose C.quotient J SphereLayers.Origin.S.generator
              ∙ F.homotopy (J ∘∙ C.quotient) (const∙ _ _) (λ _ → snd (J ∘∙ C.quotient)) SphereLayers.Origin.S.generator
              ∙ F.constant _ _ SphereLayers.Origin.S.generator)
          clear (suc _ , ())
      abstract
        exists : T.∥ LiftJ.LiftData ∥₁
        exists = LiftJ.merely-lift clear

    abstract
      lift-eta : (q : A.Right) → J ∘∙ A.coextension q ≡ suspMap 59 a ∘∙ suspMap 60 η
      lift-eta q = A.lift q ∙ suspend-composite-at 59 60 a η

      clear-eta : (k : E.Left) → T.∥ E.g ∘∙ η ≡ const∙ _ _ ∥₁ →
        ∣ J ∘∙ (L.z k ∘∙ suspMap 60 η) ∣₂ ≡ 1π' 62
      clear-eta k null = cong ∣_∣₂
          (sym (∘∙-assoc J (L.z k) (suspMap 60 η))
            ∙ cong (_∘∙ suspMap 60 η) (L.L.lift k k)
            ∙ sym (suspend-composite-at 59 60 E.g η))
        ∙ cong (fst S) (T.rec (ST.squash₂ _ _) (cong ∣_∣₂) null) ∙ pres1 (snd S)
        where
        S : Cubical.Algebra.Group.Morphisms.GroupHom
          (Cubical.Homotopy.Group.Base.π'Gr 60 (S₊∙ 53)) (Cubical.Homotopy.Group.Base.π'Gr 61 (S₊∙ 54))
        S = suspMapπ'Hom {A = S₊∙ 53} 60
