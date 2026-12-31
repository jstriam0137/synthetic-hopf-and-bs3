{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeWideLow where

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import SuspendedProjectiveClass using (K)

private module ProbeZeroNormalized where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import AdamsTerms using (module At)
  open ST using (∣_∣₂)
  open IsGroupHom

  -- Normalize on the connected fibre at z = 0 before assigning the
  -- actual probe inputs. Thus the specified two low lifts are automatic.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import StableProfiles using (P2; P3; R3)
  open import AdamsStage using (Spots; module State)
  open import ProbeFreeDomain using (cB; B; insert)
  open import ProbeFreeEntry using (row)
  import TwentyRelativeStage as Stage
  import LoopFamilyReadout as Layer
  import ProbeFreeMark
  import CoherentProbeTracks
  import PrescribedProbeTracks
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
  open import ReflectedCoextension using (point)
  import ProbeFreeFourth
  import ProbeFreeNormalize
  import ProbePartialFibre as P

  module Over {W : Pointed₀} (a : W →∙ Layer.L) (o : Spots P3 42 (fiber∙ a))
    (ready : State.Ready P3 42 (fiber∙ a) o 32)
    (presented : State.From.Presented P3 42 (fiber∙ a) o P2 R3 32)
    (r : Stage.At.Realization false (fiber∙ a) o ready presented) where
    open ProbeFreeMark.Over a o using (module C; module D; X₃; β; f; p; F; F₀; p₀; k; connected; pullback; commute; marked)
    module N = ProbeFreeNormalize.Over X₃ o ready presented r using (Normal; module From)
    q : B →∙ K 55
    q = ProbeFreeNormalize.pr ∘∙ f

    Witness = Σ[ g ∈ (F₀ →∙ C.next) ] (C.projection ∘∙ g ≡ (β ∘∙ insert) ∘∙ p₀)
      × (D.cut ∘∙ g ≡ k ∘∙ p₀) × N.Normal F₀ g

    module Given (fourth : ∣ q ∣₂ ≡ row 4) where
      open ProbeFreeFourth.At-map q fourth using (on-z; on-v)
      private
        abstract
          trivial : coHomFun∙ 55 (insert ∘∙ p₀) (row 4) ≡ 0ₕ∙ 55
          trivial = cong (coHomFun∙ 55 (insert ∘∙ p₀)) (sym fourth)
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
              (funExt λ y i → fst (snd y i)))

          finish : (g : F →∙ C.next) (z : C.projection ∘∙ g ≡ β ∘∙ p)
            (y : F₀ →∙ F) (e : p ∘∙ y ≡ insert ∘∙ p₀) →
            (b : F₀ →∙ C.next) → C.projection ∘∙ b ≡ C.projection ∘∙ (g ∘∙ y) → N.Normal F₀ b → Witness
          finish g z y e b h n = b , path , marked b path , n
            where
            path : C.projection ∘∙ b ≡ (β ∘∙ insert) ∘∙ p₀
            path = h ∙ commute g z y e

          step : (g : F →∙ C.next) → C.projection ∘∙ g ≡ β ∘∙ p →
            (y : F₀ →∙ F) → p ∘∙ y ≡ insert ∘∙ p₀ → T.∥ Witness ∥₁
          step g z y e = T.map (λ { (b , h , n) → finish g z y e b h n })
            (N.From.Along.obtain f on-z on-v F₀ connected p₀ trivial y e g)
      abstract
        obtain : T.∥ Σ[ g ∈ (F →∙ C.next) ] C.projection ∘∙ g ≡ β ∘∙ p ∥₁ → T.∥ Witness ∥₁
        obtain lifts = T.rec2 T.squash₁ (λ { (g , z) (y , e) → step g z y e }) lifts pullback

    module Marked (fourth : ∣ q ∣₂ ≡ row 4) where
      module A = PrescribedProbeTracks.Over.At C.adjusted B β using (Null; module Given)
      module M = CoherentProbeTracks.Over C.F.q using (Same; path; trans)
      open ProbeFreeFourth.At-map q fourth using (on-z; on-v)

      pull : typ F₀ → typ F
      pull u = fst insert (fst u) , snd u
      private
        abstract
          trivial : coHomFun∙ 55 (insert ∘∙ p₀) (row 4) ≡ 0ₕ∙ 55
          trivial = cong (coHomFun∙ 55 (insert ∘∙ p₀)) (sym fourth)
            ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
              (funExt λ y i → fst (snd y i)))

          specialize : T.∥ Σ[ y ∈ (F₀ →∙ F) ] (fst y ≡ pull) × (p ∘∙ y ≡ insert ∘∙ p₀) ∥₁
          specialize = T.rec T.squash₁ step (inhabited (isConnectedPath 1 c (pull (pt F₀)) (pt F)))
            where
            c : isConnected 2 (typ F)
            c = isConnectedSubtr 2 50 (P.At.Over.connected C.adjusted B β cB)
            step : (l : pull (pt F₀) ≡ pt F) →
              T.∥ Σ[ y ∈ (F₀ →∙ F) ] (fst y ≡ pull) × (p ∘∙ y ≡ insert ∘∙ p₀) ∥₁
            step l = T.map (λ e → (pull , l) , refl , e) (Iso.fun ST.PathIdTrunc₀Iso
              (point (isConnectedSubtr 3 49 cB) (p ∘∙ (pull , l)) (insert ∘∙ p₀) refl))

      module With (a₀ : A.Null (0 , tt)) (a₁ : A.Null (1 , tt))
         (a₂ : A.Null (2 , tt)) (a₃ : A.Null (3 , tt)) where
        module J = A.Given a₀ a₁ a₂ a₃
        Fixed = Σ[ w ∈ Witness ] ((u : typ F₀) →
          M.Same (fst (fst w) u) (J.section (pull u)))
        abstract
          fixed : T.∥ Fixed ∥₁
          fixed = T.rec2 T.squash₁
            (λ { (g , eq , z) (y , yp , e) → step g eq z y yp e })
            (J.obtain (isConnectedSubtr 3 41 (C.connected (fst ready)))) specialize
            where
            step : (g : F →∙ C.next) → fst g ≡ J.section → C.projection ∘∙ g ≡ β ∘∙ p →
              (y : F₀ →∙ F) → fst y ≡ pull → p ∘∙ y ≡ insert ∘∙ p₀ → T.∥ Fixed ∥₁
            step g eq z y yp e = T.map (λ { (b , h , s , n) →
              let p′ = h ∙ commute g z y e in
              (b , p′ , marked b p′ , n) , λ u → M.trans (s u) (M.path (λ i → eq i (yp i u))) })
              (N.From.Along.preserved f on-z on-v F₀ connected p₀ trivial y e g)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import AdamsTerms using (H; module At)

private module ProbeIntegralInput where
  -- The class x has an integral lift before any equations are imposed.
  -- Its projective term is an ordinary monomial. The other term
  -- Sq³r = Sq¹ Sq²r is the reduction of an integral Bockstein.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺; SqRed⁺-natural)
  open import SteenrodOnClasses using (first-word)
  open import TowerProbe using (B; module I; G; p; r; x; a; u; value; module L)
  import SphereReductionDomain
  import IntegralCupSection
  import IntegralFirstSquare
  import IntegralModTwoSum
  import SuspendedReduction
  import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
  open ST using (∣_∣₂)

  module Z = SphereReductionDomain.At 50
  private
    module A = IntegralCupSection.On B
    module J = SphereReductionDomain.At 7 using (Z; s)
    l b : B →∙ I.Z
    l = fst , refl
    b = snd , refl

    monomial : A.Represents 6 ∣ fst u ∣₂
    monomial = A.change (cong (A.cupH⁺ 2 6 (A.Red 0 l)) (A.combine 2 (A.Red 0 l) (A.Red 0 l) 2 (A.Red 0 b))
      ∙ A.combine 4 (A.Red 0 l) (A.cupH⁺ 2 2 (A.Red 0 l) (A.Red 0 l)) 2 (A.Red 0 b))
      (A.times l 4 (A.times l 2 (A.times l 0 (b , refl))))

    z : B →∙ J.Z
    z = fst monomial
    module S = SuspendedReduction.From B 8 (6 , refl) z
    module E = IntegralFirstSquare.Degree 48 using (reads; β)
    module W = At (K 50) using (module R)
    module X = At G
    module M = AbGroupStr (snd (H G 51))
    module N = AbGroupStr (snd X.V)
    module Y = Cancel.At.With X.V X.M.action X.two (fst (X.R.embed 48) ∣ r ∣₂) using (sound)
    ι = ∣ idfun∙ (K 50) ∣₂
    q = Sq⁺∙ 48 2 ∘∙ r

    abstract
      bottom : ∣ J.s ∘∙ z ∣₂ ≡ ∣ u ∣₂
      bottom = T.rec (ST.squash₂ _ _)
        (λ h → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 8) h))
        (Iso.fun ST.PathIdTrunc₀Iso (snd monomial))

      rise : ∣ Z.s ∘∙ S.raise 43 ∣₂ ≡ ∣ a ∣₂
      rise = S.agrees 43 ∙ L.agrees 43 8 ∣ J.s ∘∙ z ∣₂ ∙ cong (fst (L.up 43 8)) bottom ∙ sym value

      first : ∣ Z.s ∘∙ E.β ∣₂ ≡ SqRed⁺ 50 1 ι
      first = E.reads ∙ W.R.faithful 51 _ _
        (first-word {X = K 50} {n = 50} ι ∙ sym (W.R.square 50 1 ι))

      pull : ∣ Z.s ∘∙ (E.β ∘∙ q) ∣₂ ≡ SqRed⁺ 48 3 ∣ r ∣₂
      pull = cong ∣_∣₂ (sym (∘∙-assoc Z.s E.β q)) ∙ cong (coHomFun∙ 51 q) first
        ∙ SqRed⁺-natural 50 1 q ι ∙ cong (SqRed⁺ 50 1) (cong ∣_∣₂ (∘∙-idʳ q))
        ∙ X.R.faithful 51 _ _ (X.R.word-agrees 48 (1 ∷ 2 ∷ []) ∣ r ∣₂
          ∙ sym (N.+IdR _) ∙ sym (Y.sound 5 ((1 ∷ 2 ∷ []) ∷ []))
          ∙ Y.sound 5 ((3 ∷ []) ∷ []) ∙ N.+IdR _ ∙ sym (X.R.word-agrees 48 (3 ∷ []) ∣ r ∣₂))

  lift : G →∙ Z.Z
  lift = IntegralModTwoSum.At.sum 50 (S.raise 43 ∘∙ p) (E.β ∘∙ q)
  abstract
    reduces : ∣ Z.s ∘∙ lift ∣₂ ≡ ∣ x ∣₂
    reduces = IntegralModTwoSum.At.reads 50 (S.raise 43 ∘∙ p) (E.β ∘∙ q)
      ∙ cong₂ M._+_ (cong ∣_∣₂ (sym (∘∙-assoc Z.s (S.raise 43) p)) ∙ cong (coHomFun∙ 51 p) rise) pull
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

private module ProbePullNormalize where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Sigma using (_×_; ΣPathP)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

  private module ProbeFreeInputs where
    open ST using (∣_∣₂)
    open IsGroupHom

    -- Specialize the integral first coordinate and the two free
    -- mod-two coordinates. The last integral coordinate is inherited
    -- from the supplied lift, so its full projection is retained.
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import StableProfiles using (P3)
    open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
    open import TwentyRelativeDomain using (coordinates)
    open import ProbeFreeDomain using (L; insert; module I; module J)
    open import LoopFiberBoundary using (proj)
    import MarkedLoopAxis
    import ProbeFreeMark
    import ProbePartialFibre
    import LoopFamilyReadout as Layer
    import ReflectedCoextension

    module Over {W : Pointed₀} (a : W →∙ Layer.L) (o : Observations (fiber∙ a) (coordinates P3))
      (c : isConnected 44 (typ (fiber∙ a))) where
      open ProbeFreeMark.Over a o using (module C; module D; X₃; β; F₀; p₀; k; j₀; base₀)
      module Given (G : Pointed₀) (x v : G →∙ K 51) (w : G →∙ K 61)
        (χ : G →∙ I.Z) (reduces : ∣ I.s ∘∙ χ ∣₂ ≡ ∣ x ∣₂)
        (U : Pointed₀) (to-G : U →∙ G) where
        module A = MarkedLoopAxis.On a D.low G x v w using (j; k; projects; along)
        marked : U →∙ fiber∙ D.low
        marked = A.k ∘∙ to-G
        j : U →∙ X₃
        j = A.j ∘∙ to-G

        module Along (g : U →∙ C.next) (e : C.p ∘∙ (C.projection ∘∙ g) ≡ j) where
          h : U →∙ L
          fst h t = (fst χ (fst to-G t) , fst v (fst to-G t)) , fst w (fst to-G t) ,
            fst (C.q ∘∙ (C.projection ∘∙ g)) t
          snd h i = (snd (χ ∘∙ to-G) i , snd (v ∘∙ to-G) i) , snd (w ∘∙ to-G) i ,
            snd (C.q ∘∙ (C.projection ∘∙ g)) i
          private
            ux = ProbeFreeDomain.x ∘∙ insert
            uv = ProbeFreeDomain.v ∘∙ insert
            uw = ProbeFreeDomain.w ∘∙ insert
            abstract
              vx : ∣ ux ∘∙ h ∣₂ ≡ ∣ x ∘∙ to-G ∣₂
              vx = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = (I.s ∘∙ χ) ∘∙ to-G} (isHomogeneousEM {G = ℤ/2} 51) refl)
                ∙ cong (coHomFun∙ 51 to-G) reduces
              vv : uv ∘∙ h ≡ v ∘∙ to-G
              vv = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl
              vw : uw ∘∙ h ≡ w ∘∙ to-G
              vw = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl

              compare : ux ∘∙ h ≡ x ∘∙ to-G → k ∘∙ h ≡ marked
              compare p = sym (MarkedLoopAxis.On.along a D.low L ux uv uw h)
                ∙ (λ i → MarkedLoopAxis.On.k a D.low U (p i) (vv i) (vw i)) ∙ A.along to-G

              base : C.p ∘∙ ((β ∘∙ insert) ∘∙ h) ≡ proj D.low ∘∙ (k ∘∙ h)
              base = sym (∘∙-assoc C.p (β ∘∙ insert) h)
                ∙ cong (_∘∙ h) (base₀ ∙ sym (MarkedLoopAxis.On.projects a D.low L ux uv uw))
                ∙ ∘∙-assoc (proj D.low) k h
              input : proj D.low ∘∙ marked ≡ j
              input = sym (∘∙-assoc (proj D.low) A.k to-G) ∙ cong (_∘∙ to-G) A.projects

              brings : k ∘∙ h ≡ marked → T.∥ C.projection ∘∙ g ≡ (β ∘∙ insert) ∘∙ h ∥₁
              brings q = Iso.fun ST.PathIdTrunc₀Iso
                (ReflectedCoextension.point (isConnectedSubtr 3 41 (C.connected c))
                  (C.projection ∘∙ g) ((β ∘∙ insert) ∘∙ h) (funExt λ t → ΣPathP
                    ((λ i → fst (path i) t) , refl)))
                where
                path : C.p ∘∙ (C.projection ∘∙ g) ≡ C.p ∘∙ ((β ∘∙ insert) ∘∙ h)
                path = e ∙ sym input ∙ cong (proj D.low ∘∙_) (sym q) ∙ sym base

          abstract
            obtain : T.∥ Σ[ y ∈ (U →∙ F₀) ] (p₀ ∘∙ y ≡ h) × ((β ∘∙ insert) ∘∙ h ≡ C.projection ∘∙ g)
              × (k ∘∙ h ≡ marked) ∥₁
            obtain = T.rec T.squash₁ (λ p → step (compare p)) (Iso.fun ST.PathIdTrunc₀Iso vx)
              where
              step : k ∘∙ h ≡ marked →
                T.∥ Σ[ y ∈ (U →∙ F₀) ] (p₀ ∘∙ y ≡ h) × ((β ∘∙ insert) ∘∙ h ≡ C.projection ∘∙ g)
                  × (k ∘∙ h ≡ marked) ∥₁
              step q = T.rec T.squash₁ (λ r → T.map (λ { (y , p) → y , p , sym r , q })
                (ProbePartialFibre.At.Over.receive C.adjusted L (β ∘∙ insert) U h g r)) (brings q)

  open ST using (∣_∣₂)
  open IsGroupHom

  -- Transfer the simultaneous three-slot normalization and low lift.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import StableProfiles using (P2; P3; R3)
  open import AdamsStage using (Spots; module State)
  open import ProbeFreeDomain using (L; insert; module I)
  import TwentyRelativeStage as Stage
  import LoopFamilyReadout as Layer
  import ProbeFreeMark
  import ProbeFreeNormalize

  private
    abstract
      paste : {A B C D : Pointed₀} (p : A →∙ B) (h : C →∙ B) (y : C →∙ A)
        {Y : Pointed₀} (j : Y →∙ D) (v : B →∙ D) (g : A →∙ Y) (u : C →∙ D) →
        j ∘∙ g ≡ v ∘∙ p → p ∘∙ y ≡ h → v ∘∙ h ≡ u → j ∘∙ (g ∘∙ y) ≡ u
      paste p h y j v g u f r e = sym (∘∙-assoc j g y) ∙ cong (_∘∙ y) f ∙ ∘∙-assoc v p y
        ∙ cong (v ∘∙_) r ∙ e

      pull : {A Y U : Pointed₀} (n : ℕ) (g : U →∙ Y) (y : A →∙ U) (x : fst (H Y n)) →
        coHomFun∙ n g x ≡ 0ₕ∙ n → coHomFun∙ n (g ∘∙ y) x ≡ 0ₕ∙ n
      pull n g y x z = sym (Functor.compose ℤ/2 n y g x) ∙ cong (coHomFun∙ n y) z
        ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} n y))

  module Over {W : Pointed₀} (a : W →∙ Layer.L) (o : Spots P3 42 (fiber∙ a))
    (ready : State.Ready P3 42 (fiber∙ a) o 32)
    (presented : State.From.Presented P3 42 (fiber∙ a) o P2 R3 32)
    (r : Stage.At.Realization false (fiber∙ a) o ready presented) where
    open ProbeFreeMark.Over a o using (module C; module D; X₃; β; F₀; p₀; k)
    open ProbeZeroNormalized.Over a o ready presented r using (Witness)
    open ProbeFreeNormalize.Over X₃ o ready presented r using (Normal; module R)

    module Given (G : Pointed₀) (x v : G →∙ K 51) (w : G →∙ K 61)
      (χ : G →∙ I.Z) (reduces : ∣ I.s ∘∙ χ ∣₂ ≡ ∣ x ∣₂)
      (U : Pointed₀) (to-G : U →∙ G) where
      module A = ProbeFreeInputs.Over.Given a o (fst ready) G x v w χ reduces U to-G using (j; marked; module Along)

      Goal : (U →∙ C.next) → Type
      Goal g = T.∥ Σ[ b ∈ (U →∙ C.next) ] (C.projection ∘∙ b ≡ C.projection ∘∙ g)
        × (D.cut ∘∙ b ≡ A.marked) × Normal U b ∥₁

      module Along (g : U →∙ C.next) (e : C.p ∘∙ (C.projection ∘∙ g) ≡ A.j) where
        open A.Along g e using (h)
        private
          abstract
            step : (y : U →∙ F₀) → p₀ ∘∙ y ≡ h → (β ∘∙ insert) ∘∙ h ≡ C.projection ∘∙ g →
              k ∘∙ h ≡ A.marked → Witness → Goal g
            step y u v z (b , h′ , k′ , n₀ , n₁ , n₂) =
              T.∣ b ∘∙ y , paste p₀ h y C.projection (β ∘∙ insert) b (C.projection ∘∙ g) h′ u v ,
                paste p₀ h y D.cut k b A.marked k′ u z ,
                pull 46 b y R.a n₀ , pull 53 b y R.b n₁ , pull 55 b y R.d n₂ ∣₁

        abstract
          obtain : T.∥ Witness ∥₁ → Goal g
          obtain s = T.rec2 T.squash₁ (λ { (y , p , q , u) t → step y p q u t })
            (A.Along.obtain g e) s

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open ST using (∣_∣₂)
open IsGroupHom

-- Simultaneous normalization over the actual comparison probe.
-- It keeps the projection fixed, including its integral coordinate,
-- and identifies the full lift to the two lowest observations.
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import StableTower using (T₁₂; x₃)
open import TowerProbe using (G; x; v; w)
open import TowerProbeEquations using (module I; module From) renaming (module C to G₀)
import StableTimeline
import MarkedLoopAxis
import MarkedLowStage
import ProbeFreeLoop

import ProbeWideEquations

import ProbeWideLift
import TwentyRelativeDomain
import TwentyRelativeStage as Stage

module Over (t : T₁₂) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ G₀.h) where
  open StableTimeline.Over t using (module B₂; t₃; X₃; o₃)
  open ProbeWideEquations.On c e public using (U; to-G)
  module C = TwentyRelativeDomain.On false X₃ o₃
  private module D = MarkedLowStage.Over X₃ o₃ using (cut; low)
  module J = ProbeWideLift.Over t c e using (Proof; j; exists)
  ready = fst (snd (snd (x₃ t₃)))
  presented = snd (snd (snd (x₃ t₃)))
  Realization = Stage.At.Realization false X₃ o₃ ready presented

  k : U →∙ fiber∙ D.low
  k = MarkedLoopAxis.On.k B₂.S.q D.low G x v w ∘∙ to-G

  module Given (r : Realization) where
    Low : (U →∙ C.next) → Type
    Low g = (∣ fst (r (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46) × (∣ fst (r (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
      × (∣ fst (r (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
    Result : (U →∙ C.next) → Type
    Result g = T.∥ Σ[ b ∈ (U →∙ C.next) ] (C.projection ∘∙ b ≡ C.projection ∘∙ g)
      × (D.cut ∘∙ b ≡ k) × Low b ∥₁
    Proof = Σ[ b ∈ (U →∙ C.next) ] (C.p ∘∙ (C.projection ∘∙ b) ≡ J.j)
      × (D.cut ∘∙ b ≡ k) × Low b

    private
      abstract
        uniform : T.∥ ProbeZeroNormalized.Over.Witness B₂.S.q o₃ ready presented r ∥₁
        uniform = ProbeZeroNormalized.Over.Given.obtain B₂.S.q o₃ ready presented r
          (ProbeFreeLoop.Over.fourth t) (ProbeFreeLoop.Over.exists t)

    abstract
      normalize : (g : U →∙ C.next) → C.p ∘∙ (C.projection ∘∙ g) ≡ J.j → Result g
      normalize g p = ProbePullNormalize.Over.Given.Along.obtain B₂.S.q o₃ ready presented r
        G x v w ProbeIntegralInput.lift ProbeIntegralInput.reduces U to-G g p uniform

      obtain : T.∥ Proof ∥₁
      obtain = T.rec T.squash₁ step J.exists
        where
        step : J.Proof → T.∥ Proof ∥₁
        step (g , p) = T.map (λ { (b , t , r) → b , cong (C.p ∘∙_) t ∙ p , r }) (normalize g p)
