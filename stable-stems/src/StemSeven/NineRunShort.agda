{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunShort where

open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private
  module NineRunHopf where
    -- Read the full James–Hopf map on the first two cells of the actual
    -- circle bundle. Its restriction agrees with suspension of collapse.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc; snotz)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.Data.Unit using (tt; Unit)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    import StemSeven.MiddleCoordinates
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.InitialPair using (class₂)
    open import StemSeven.EnhancedChain using (Enhanced)
    open import StemSeven.PairCollapse using (inc; collapse)
    open import StemSeven.RimRunJames using (extension)
    open import StemSeven.NineRunClass using (U; V; σ; Agreement; at-unit; detects)
    import StemSeven.NineRunClass as H
    import StemSeven.NineRunCell as Cell
    import StemSeven.LoopPower as Pow
    import SyntheticGeometry.Cellular.HomotopyDimension as D

    private
      point : (n : ℕ) → D.Dimension ℓ-zero n Unit
      point 0 = D.unit
      point (suc n) = D.weaken (point n)

      abstract
        compare : (a : S₊ 3 → S₊ 3) (f g : P.cofib a → typ V) →
          ST.∣ Pow.linear ∘ f ∣₂ ≡ ST.∣ Pow.linear ∘ g ∣₂ → T.∥ f ≡ g ∥₁
        compare a f g h = T.rec T.squash₁ (λ q →
          let E = λ x → Path (fiber Pow.linear (Pow.linear (f x)))
                (f x , refl) (g x , sym (funExt⁻ q x))
          in T.map (λ p → funExt λ x → cong fst (p x))
            (D.pushout 3 (λ _ → tt) a (D.sphere 3) (point 4) (D.weaken (D.sphere 3))
              E (λ x → isConnectedPath 5 (detects _) _ _)))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = Pow.linear ∘ f} {b = Pow.linear ∘ g}) h)

    module On (e : Enhanced) where
      open Enhanced e
      open Cell.On e using (r₇; j; calibration)
      private
        module With (h : U →∙ V) (agree : Agreement h) where
          π : R → typ U
          π = fst
          f : R → typ V
          f = fst h ∘ fst
          x : coHom 4 R
          x = ST.∣ Pow.linear ∘ f ∣₂
          abstract
            nonzero : ¬ x ≡ 0ₕ 4
            nonzero p = Cell.nonzero (check (H.On.calibrated h agree))
              where
              check : (StemSeven.MiddleCoordinates.D₂ ≡ H.On.a h agree)
                Cubical.Data.Sum.Base.⊎ (StemSeven.MiddleCoordinates.D₂ ≡ -ₕ H.On.a h agree) →
                class₂ ≡ 0ₕ 4
              check (inl r) = cong (coHomFun 4 π) r ∙ p
              check (inr r) = cong (coHomFun 4 π) r
                ∙ cong -ₕ_ p ∙ GroupTheory.inv1g (coHomGr 4 R)

            law : T.∥ f ∘ j ≡ fst σ ∘ collapse ∥₁
            law = compare a₃ (f ∘ j) (fst σ ∘ collapse)
              (calibration x nonzero ∙ cong ST.∣_∣₂ (funExt λ x → sym (at-unit (collapse x))))

      abstract
        extend : T.∥ Σ[ f ∈ (R → typ V) ] f ∘ j ≡ fst σ ∘ collapse ∥₁
        extend = T.rec T.squash₁ (λ { (h , p) → T.map (With.f h p ,_) (With.law h p) }) extension

private
  module NineRunCase where
    -- The suspension of a six-sphere in the first pair can lift to
    -- the bottom S⁴ only with an even stable coordinate. The odd
    -- coordinate would carry a fourth square on a doubly suspended cone.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Sum.Base using (inl; inr)
    import Cubical.Data.Empty as ⊥
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.HITs.Susp using (north; suspFun; suspFunComp)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Group.Base
    open import StemSeven.PairCollapse using (inc)
    open import StemSeven.NineRunExcision using (up)
    import StemSeven.NineRunParity as Parity
    import StemSeven.NineRunTwo as Two
    import StemSeven.SquareVanishing as V

    module On (q : Parity.Map) (covers : Parity.Triples q) (a : S₊ 3 → S₊ 3) (two : Two.Two a)
      (detect : ¬ V.Vanish (P.cofib∙ (up 2 (inc a) ∘ suspFun (fst q))) 5 4) where
      open Two.On a two
      module C = Parity.On q covers H post twice
      private
        ν : S₊∙ 8 →∙ S₊∙ 5
        ν = suspFun (fst q) , refl
        abstract
          below : (β : S₊ 6 → P.cofib a) → V.Vanish (P.cofib∙ (up 2 β)) 5 4
          below β = V.suspend (suspFun β) 4 4
            (V.suspend β 3 4 (V.above (P.cofib∙ β) 3 4 (0 , refl)))

          even : (β : S₊ 6 → P.cofib a) (y : S₊∙ 8 →∙ S₊∙ 5) →
            fst i ∘ fst y ≡ up 2 β → T.∥ up 2 β ≡ (λ _ → north) ∥₁
          even β y h = T.rec T.squash₁ (λ
            { (inl r) → T.map (λ s → sym h ∙ cong fst s)
              (Iso.fun (ST.PathIdTrunc₀Iso {a = i ∘∙ y} {b = const∙ _ _}) r)
            ; (inr r) → T.rec T.squash₁ (λ s → ⊥.rec (detect
              (subst (λ x → V.Vanish (P.cofib∙ x) 5 4) (sym h ∙ cong fst s) (below β))))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = i ∘∙ y} {b = i ∘∙ ν}) r) }) (C.either ST.∣ y ∣₂)

      abstract
        null : (β : S₊ 6 → P.cofib a) (z : S₊ 7 → S₊ 4) →
          suspFun (inc a) ∘ z ≡ suspFun β → T.∥ up 2 β ≡ (λ _ → north) ∥₁
        null β z p = even β (suspFun z , refl)
          (sym (suspFunComp (suspFun (inc a)) z) ∙ cong suspFun p)

private
  module NineRunWitness where
    -- A mod-two class on the quaternionic cone extends over the cone
    -- obtained by composing the attachment with the bottom inclusion.
    -- Its fourth square cannot vanish after this extension.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Nat.Order using (≤-refl)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (suspFun)
    import Cubical.HITs.Pushout as P
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
    import HopfInvariantOne.Geometry.SuspendedSqWitness as W
    import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Comparison
    import StemThree.SphereThomSqFour as Thom
    import CayleyDicksonPointedProjection as Hopf
    import StemSeven.SquareVanishing as V

    K = EM∙ ℤ/2 5
    ν = suspFun (fst Hopf.projection-pointed)
    C = P.cofib∙ ν

    private
      module U = Hopf.Q.Hopf.Uniform
      abstract
        nz : ¬ V.Vanish C 5 4
        nz vanish =
          let w = W.suspend-attachment (fst Hopf.projection-pointed) 4 4 ≤-refl (1 , refl)
                (Thom.Family.witness U.family U.northChart U.totalEquiv)
          in Comparison.At.detects C 5 4 (1 , refl) w (vanish (fst w))

    module On {X : Type₀} (i : S₊ 5 → X)
      (extend : (g : S₊ 5 → typ K) → T.∥ Σ[ h ∈ (X → typ K) ] h ∘ i ≡ g ∥₁) where
      B = P.cofib∙ (i ∘ ν)
      private
        j : C →∙ B
        fst j (P.inl _) = P.inl tt
        fst j (P.inr x) = P.inr (i x)
        fst j (P.push a k) = P.push a k
        snd j = refl

        module LiftClass (u : C →∙ K) (h : X → typ K) (p : h ∘ i ≡ fst u ∘ P.inr) where
          v : B →∙ K
          fst v (P.inl _) = fst u (P.inl tt)
          fst v (P.inr x) = h x
          fst v (P.push a k) = (cong (fst u) (P.push a) ∙ sym (funExt⁻ p (ν a))) k
          snd v = snd u

          restrict : u ≡ v ∘∙ j
          restrict = →∙Homogeneous≡ (isHomogeneousEM 5) (funExt λ
            { (P.inl _) → refl
            ; (P.inr x) → sym (funExt⁻ p x)
            ; (P.push a k) → λ l → compPath-filler (cong (fst u) (P.push a)) (sym (funExt⁻ p (ν a))) l k })

        abstract
          down : V.Vanish B 5 4 → V.Vanish C 5 4
          down silent = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            T.rec (ST.squash₂ _ _) (λ { (h , p) →
              let module L = LiftClass u h p
              in cong (SqRed⁺ 5 4) (cong ST.∣_∣₂ L.restrict)
                ∙ sym (SqRed⁺-natural 5 4 j ST.∣ L.v ∣₂)
                ∙ cong (coHomFun∙ 9 j) (silent ST.∣ L.v ∣₂)
                ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} 9 j)) }) (extend (fst u ∘ P.inr))

      abstract
        obstruction : ¬ V.Vanish B 5 4
        obstruction p = nz (down p)

private
  module NineRunAttach where
    -- The seventh-cell attachment is already null after two suspensions.
    -- The full James–Hopf map controls the coordinate over the upper
    -- cell of X₄. The remaining bottom component is eliminated by Sq⁴.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Group.Base
    open import HopfKernel.AttachmentKernel using (post-injective)
    open import StemSeven.EnhancedChain using (Enhanced)
    open import StemSeven.PairCollapse using (inc; collapse)
    open import StemSeven.NineRunExcision using (up; compose)
    open import StemSeven.NineRunClass using (V; σ)
    open import StemSeven.NineRunParity using (Triples)
    open import CayleyDicksonPointedProjection using (projection-pointed)

    import StemSeven.NineRunBottom as Bottom
    import StemSeven.NineRunCell as Cell
    import StemSeven.NineRunEta as Eta

    import StemSeven.NineRunTwo as Two

    import StemSeven.InitialDegree as Degree

    private
      abstract
        reflect : (y : S₊ 6 → S₊ 4) (b : typ V) → fst σ ∘ y ≡ (λ _ → b) →
          T.∥ y ≡ (λ _ → south) ∥₁
        reflect y b p = Tr.rec T.squash₁ (λ q →
          let u : S₊∙ 6 →∙ S₊∙ 4
              u = y , q
              f = σ ∘∙ u
              n = constantPointed≡ f (p ∙ funExt (λ _ → sym (funExt⁻ p (ptSn 6)) ∙ snd f))
              k = post-injective 5 σ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4))
          in T.map (λ r → cong fst r ∙ funExt (λ _ → merid (ptSn 3)))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = u} {b = const∙ _ _}) (k ST.∣ u ∣₂ (cong ST.∣_∣₂ n))))
          (fst (isConnectedPath 1 (isConnectedSubtr 2 3 (sphereConnected 4)) (y (ptSn 6)) (ptSn 4)))

    module On (e : Enhanced) where
      open Enhanced e
      open Bottom.On e using (i; lift-six)
      open Cell.On e using (r₇; j)
      abstract
        upper : (β : S₊ 6 → P.cofib a₃) → i ∘ β ≡ a₆ →
          T.∥ collapse ∘ β ≡ (λ _ → south) ∥₁
        upper β v = T.rec T.squash₁ (λ { (f , p) →
          let g = f ∘ r₇
          in reflect (collapse ∘ β) (g (P.inl tt))
            (cong (_∘ β) (sym p) ∙ cong (λ w → g ∘ inc a₆ ∘ w) v
              ∙ funExt (λ x → cong g (sym (P.push x)))) }) (NineRunHopf.On.extend e)

      module Using (covers : Triples projection-pointed) where
        private
          two : Two.Two a₃
          two = Degree.On.pointed e
          module M = Two.On a₃ two
          module W = NineRunWitness.On (up 2 (inc a₃)) M.extension
          module Z = NineRunCase.On projection-pointed covers a₃ two W.obstruction
        abstract
          split : T.∥ up 2 a₆ ≡ (λ _ → north) ∥₁
          split = T.rec T.squash₁ (λ { (β , p) → T.rec T.squash₁ (λ q →
            T.rec T.squash₁ (λ { (z , s) → T.map (λ h → cong (up 2) (sym p)
              ∙ compose 2 i β ∙ cong (up 2 i ∘_) h) (Z.null β z s) })
              (Eta.Pair.bottom a₃ β q)) (upper β p) }) (lift-six a₆)

    abstract
      split : Triples projection-pointed → (e : Enhanced) →
        T.∥ up 2 (Enhanced.a₆ e) ≡ (λ _ → north) ∥₁
      split covers e = On.Using.split e covers

-- This route to the postcomposition theorem requires no test on
-- π₉(S³) or on η³. The splitting is independent of both vanishing stems.
open import Cubical.HITs.Susp using (suspFun; suspFunConst; north)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.LowerStableStems using (Fourth; Fifth)
open import StemSeven.NineRunParity using (Triples)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.WeakSix using (Nine)
open NineRunAttach public using (split)
open import CayleyDicksonPointedProjection using (projection-pointed)
import StemSeven.NineRunResult as Result

abstract
  local : Triples projection-pointed → (e : Enhanced) → Result.On.Local e
  local covers e _ = T.map (λ h → north , (cong (up 3) h ∙ cong (up 2) (suspFunConst north)
    ∙ cong suspFun (suspFunConst north) ∙ suspFunConst north)) (split covers e)

  nine : Triples projection-pointed → Fourth → Fifth → Nine
  nine covers four five p x = T.rec (ST.squash₂ _ _) (λ e →
    Result.On.finish e four five (local covers e) p x) stages
