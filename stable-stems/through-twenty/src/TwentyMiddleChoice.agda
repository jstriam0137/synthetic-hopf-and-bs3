{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyMiddleChoice where

-- A chosen null component for W₁₉η gives H₂₀ = η. Subtract
-- the H₁₉ = 0 representative of its stable part to lift W₂₁.

private module JamesTrackImage where
  -- A specified component of nullhomotopies of W ∘ b gives a
  -- specified class having James invariant b. This is the pointed
  -- version of exactness at the attaching map.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.HLevels using (isSetΣ)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import HopfInvariantOne.Geometry.FiberSequence using (module FiberSequence)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
  open import LoopFibreClasses using (module LiftMap)
  open import LowMooreAdjoint using (up)
  import StemSeven.JamesStage as Stage
  import StemSeven.RimRunSquare as Rim
  import JamesInvariant
  open ST using (∣_∣₂)

  module Over {X Y : Pointed₀} (f : X →∙ Y) where
    private
      module V = FiberSequence f
      β = boundary f
      e : Ω Y ≃∙ fiber∙ V.inclusion
      fst e = isoToEquiv (invIso V.fiber-loop-iso)
      snd e = ΣPathP (snd β , refl)

      over : projection V.inclusion ∘∙ ≃∙map e ≡ β
      over = ΣPathP (refl , sym (rUnit (snd β)))

    abstract
      loop : {D : Pointed₀} (h : D →∙ fiber∙ f) (q : projection f ∘∙ h ≡ const∙ _ _) →
          Σ[ a ∈ (D →∙ Ω Y) ] β ∘∙ a ≡ h
      loop {D} h q = a , cong (_∘∙ a) (sym over) ∙ ∘∙-assoc (projection V.inclusion) (≃∙map e) a
          ∙ cong (projection V.inclusion ∘∙_) (Iso.sec E L.w) ∙ L.projects
          where
          module L = LiftMap V.inclusion h q
          E : Iso (D →∙ Ω Y) (D →∙ fiber∙ V.inclusion)
          E = pre∘∙equiv e
          a : D →∙ Ω Y
          a = Iso.inv E L.w

  module At (r k : ℕ)
      (read : 3 + k + 2 ≤ 3 · Stage.At.d r)
      (rim : 2 + k + 2 ≤ Stage.At.t r) where
    module J = JamesInvariant.James r k read rim
    module M = J.M
    private
      module R = Rim.At r
      j = projection M.bottom
      w = R.W.w
    abstract
      lift : (b : S₊∙ (2 + k) →∙ S₊∙ M.s) →
        ST.∥ w ∘∙ b ≡ const∙ _ _ ∥₂ → Σ[ x ∈ fst J.Y ] fst J.H x ≡ ∣ b ∣₂
      lift b = ST.rec (isSetΣ ST.squash₂ (λ _ → isProp→isSet (ST.squash₂ _ _))) λ q →
        let g , t = Over.loop M.bottom (M.rim ∘∙ b)
              (sym (∘∙-assoc j M.rim b) ∙ cong (_∘∙ b) R.compare ∙ q)
            v = ∣ up g ∣₂
        in fst (fst J.read-equiv) v ,
          sym (retEq (fst J.rim-equiv) _) ∙ cong (invEq (fst J.rim-equiv))
            (J.value v ∙ cong ∣_∣₂
              (cong (boundary M.bottom ∘∙_) (Iso.ret ΩSuspAdjointIso g) ∙ t))
            ∙ retEq (fst J.rim-equiv) _

private module TwentyMiddleTrack where
  -- Start with the marked triple desuspension of W₁₉. Moving η
  -- through it exposes EW₁₉, which contracts on representatives.
  -- The epimorphisms on the nineteenth diagonal make this recipe
  -- independent of both a representative and its comparison path.

  open import Cubical.Foundations.Prelude
  import Cubical.HITs.SetTruncation as ST

  private module EvenInterchangeTrack where
    -- For even-dimensional factors both swaps carry positive sign.
    -- Keeping the unbased homotopy gives a specified component of
    -- pointed comparisons as soon as the target sphere is 2-connected.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed using (pt; _→∙_; _∘∙_)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊; isConnectedPathSⁿ)
    open import Cubical.HITs.Sn.Multiplication using (-S^; -S^·2)
    open import Cubical.HITs.Susp using (suspFun; suspFun∙; suspFunComp)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected using (isConnectedPathP; isConnectedSubtr')
    open import SuspensionComposition using (S; raise; module Along)
    open import SuspensionCup using (cup; natural; ext)
    open import GradedInterchange using (twist; module Edge)
    open import JoinInterchange using (normalize-many)

    private
      D : ℕ → Type₀
      D n = S₊ (suc (suc n))

      suspend : (a b k : ℕ) → S a →∙ S b → D (k + a) → D (k + b)
      suspend a b k f = fst (Along.ordinary a b (suc k) f)

      abstract
        mark : {n m : ℕ} (f g : S n →∙ S (suc (suc (suc m)))) →
          fst f ≡ fst g → ST.∥ f ≡ g ∥₂
        mark {n} {m} f g p = Tr.rec ST.squash₂ (λ q → ST.∣ ΣPathP (p , q) ∣₂)
          (fst (isConnectedSubtr' (suc m) 2 (isConnectedPathP (suc (suc (suc m)))
            {A = λ i → p i (pt (S n)) ≡ pt (S (suc (suc (suc m))))}
            (isConnectedPathSⁿ (suc (suc (suc m))) _ _) (snd f) (snd g))))

    module Square (a k c d : ℕ) (f : S a →∙ S (suc k)) (g : S c →∙ S d)
      (p : a + c ≡ c + a) (q : (suc k) + c ≡ c + (suc k))
      (r : a + d ≡ d + a) (s : (suc k) + d ≡ d + (suc k))
      (F : D (a + c) → D ((suc k) + c)) (H : D (a + d) → D ((suc k) + d))
      (liftF : PathP (λ i → D (p i) → D (q i)) F (suspend a (suc k) c f))
      (liftH : PathP (λ i → D (r i) → D (s i)) H (suspend a (suc k) d f)) where

      private
        module Top = Edge a (suc k) c f p q F liftF
        module Bottom = Edge a (suc k) d f r s H liftH

        b = suc k
        x = suspend c d b g ∘ F
        y = H ∘ suspend c d a g

      module At (i j : ℕ) (u : twist c a b ≡ i + i) (v : twist d a b ≡ j + j) where
        private
          abstract
            same : suspFun x ≡ suspFun y
            same = ext a c (suc (b + d)) x y λ l t →
              cong (suspend c d b g) (Top.first l t
                ∙ cong (λ n → -S^ n (cup (suc b) c (fst f l) t)) u ∙ -S^·2 i _)
              ∙ natural c d g (suc b) (fst f l) t
              ∙ sym (Bottom.first l (fst g t)
                ∙ cong (λ n → -S^ n (cup (suc b) d (fst f l) (fst g t))) v ∙ -S^·2 j _)
              ∙ cong H (sym (natural c d g (suc a) l t))

        abstract
          track : {r : S (suc (suc (a + c))) →∙ S (suc (suc (b + c)))}
            {s : S (suc (suc (a + d))) →∙ S (suc (suc (b + d)))}
            (l : suspFun∙ F ≡ r) (h : suspFun∙ H ≡ s) →
            ST.∥ raise c d (suc (suc b)) g ∘∙ r ≡ s ∘∙ raise c d (suc (suc a)) g ∥₂
          track {r} {s} l h = mark _ _
            (sym (suspFunComp (suspend c d b g) F
              ∙ cong fst (cong₂ _∘∙_ (normalize-many c d (suc (suc b)) g) l))
            ∙ same ∙ suspFunComp H (suspend c d a g)
            ∙ cong fst (cong₂ _∘∙_ h (normalize-many c d (suc (suc a)) g)))

  private module SuspensionTrackCover where
    -- An epimorphism one dimension higher lifts homotopies on every
    -- component. At zero this is the sign in the suspended difference
    -- of two nullhomotopies. Pinch addition handles the other components.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq; retEq; secEq; compEquiv; equivToIso)
    open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv; compIso)
    open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
    open import Cubical.Functions.Surjection using (isSurjection; isEquiv→isSurjection)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using
      (π'Gr; ∙Π; -Π; ∙Π-assoc; ∙Π-rCancel; ∙Π-lCancel; ∙Π-lUnit; ∙Π-rUnit)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isHom-suspMap)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (isSurjective)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import HigherStems.TodaNullVariation using (module Adjunct)
    open import ConnectedTrackChoice using (Covers)
    import DiagonalNull as D
    open ST using (∣_∣₂)

    private
      abstract
        strip : {A B : Type₀} (f : A → B) {x y : A} {a b : B} (s : a ≡ f x) (t : f y ≡ b) →
          isSurjection (λ (p : x ≡ y) → s ∙ cong f p ∙ t) →
          isSurjection (cong {x = x} {y = y} f)
        strip f {x} {y} {a} {b} s t r p = T.map (λ { (v , e) → v ,
          sym (retEq w (cong f v)) ∙ cong (invEq w) e ∙ retEq w p }) (r (fst w p))
          where
          w : (f x ≡ f y) ≃ (a ≡ b)
          w = compEquiv (compPathrEquiv t) (compPathlEquiv s)

        translate : {n : ℕ} {Y : Pointed₀} (u : S₊∙ (suc n) →∙ Y) → isEquiv (∙Π u)
        translate u = isoToIsEquiv (iso (∙Π u) (∙Π (-Π u))
          (λ v → ∙Π-assoc u (-Π u) v ∙ cong (λ z → ∙Π z v) (∙Π-rCancel u) ∙ ∙Π-lUnit v)
          (λ v → ∙Π-assoc (-Π u) u v ∙ cong (λ z → ∙Π z v) (∙Π-lCancel u) ∙ ∙Π-lUnit v))

        via : {A B : Type₀} (f : A → B) (x : A) (u : A → A) (v : B → B) →
          isEquiv v → ((y : A) → f (u y) ≡ v (f y)) →
          isSurjection (cong {x = x} {y = x} f) → isSurjection (cong {x = u x} {y = u x} f)
        via f x u v e hom r p = T.map (λ { (q , t) → cong u q , t }) (h p)
          where
          h : isSurjection (cong {x = x} {y = x} (λ z → f (u z)))
          h = subst (λ g → isSurjection (cong {x = x} {y = x} g)) (sym (funExt hom))
            (λ q → T.rec T.squash₁ (λ { (w , t) → T.map
              (λ { (a , b) → a , cong (cong v) b ∙ t }) (r w) })
              (isEquiv→isSurjection (isEquiv→isEmbedding e (f x) (f x)) q))

    module At (n : ℕ) {Y : Pointed₀} (convert : (g : S₊∙ (suc n) →∙ Y) →
        suspFun∙ (fst g) ≡ suspMap n g) (epi : isSurjective (suspMapπ'Hom {A = Y} (suc n))) where
      private
        X = S₊∙ (suc n)
        Z = Susp∙ (typ Y)
        X' = Susp∙ (typ X)
        f = const∙ X Y
        g = idfun∙ X
        F : (X →∙ Y) → X' →∙ Z
        F = suspMap n
        L = π'Gr (suc n) Y
        H = π'Gr (suc (suc n)) Z
        E = suspMapπ'Hom {A = Y} (suc n)
        P = f ∘∙ g ≡ f
        u = D.lift f g
        Q = suspFun∙ (fst f) ∘∙ suspFun∙ (fst g) ≡ const∙ X' Z
        p : P
        p = ∘∙-idˡ f
        e = compIso (equivToIso (compPathlEquiv (sym p))) (Adjunct.comparison X Y)
        d = compIso (equivToIso (compPathlEquiv (sym (u p)))) (Adjunct.comparison X' Z)
        module V = Iso (ST.setTruncIso e)
        module W = Iso (ST.setTruncIso d)
        i = GroupStr.inv (snd H)

        abstract
          hit : (y : Q) (v : fst L) → fst E v ≡ i (W.fun ∣ y ∣₂) →
            T.∥ Σ[ q ∈ P ] u q ≡ y ∥₁
          hit y v r = find (V.inv v) (cong (fst E) (V.sec v) ∙ r)
            where
            find : (z : ST.∥ P ∥₂) → fst E (V.fun z) ≡ i (W.fun ∣ y ∣₂) →
              T.∥ Σ[ q ∈ P ] u q ≡ y ∥₁
            find = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ q h →
              T.map (λ t → q , t) (Iso.fun ST.PathIdTrunc₀Iso
                (sym (W.ret ∣ u q ∣₂) ∙ cong W.inv (cong ∣_∣₂ (D.Pair.difference f g p q)
                  ∙ cong i h ∙ GroupTheory.invInv H _) ∙ W.ret ∣ y ∣₂))

          epimorphism : isSurjection u
          epimorphism y = T.rec T.squash₁ (λ { (v , t) → hit y v t }) (epi (i (W.fun ∣ y ∣₂)))

          origin : isSurjection (cong {x = f} {y = f} F)
          origin = subst (λ l → isSurjection (cong {x = f} {y = f} l)) (funExt convert)
            (subst (λ z → isSurjection (cong {x = z} {y = f} (λ a → suspFun∙ (fst a)))) p
              (strip (λ (a : X →∙ Y) → suspFun∙ (fst a)) {x = f ∘∙ g} {y = f} _ _ epimorphism))

      abstract
        cover : Covers F
        cover x = subst (λ z → isSurjection (cong {x = z} {y = z} F)) (∙Π-rUnit x)
          (via F f (∙Π x) (∙Π (F x)) (translate (F x)) (isHom-suspMap n x) origin)

  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import LowProducts using (η)
  open import SuspensionComposition using (module Along; raise)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_) renaming (zero to z)
  import IndexedSuspensions as I
  open import JoinInterchange using (normalize-many)
  open import SuspendedClasses using (normalize)
  open import EighteenUpperColumns using (module Nineteen; A₁₆; rise)
  open import EighteenRimChoice using (generator; marked)
  open import NineteenMiddleColumns using (sixteen; seventeen)
  open import EighteenWhiteheadLift using (next)
  open import ConnectedTrackChoice using (Covers; compose; module At)
  module Cover = SuspensionTrackCover
  import WhiteheadContraction
  module Sign = EvenInterchangeTrack
  open ST using (∣_∣₂)

  private
    W = Nineteen.w
    α = raise 2 1 17 HopfMap
    F = raise 33 15 3
    Null = W ∘∙ η 34 ≡ const∙ _ _

    abstract
      same : (k : ℕ) → I.Maps.pack (suc (k + 2)) (suc (k + 1)) (raise 2 1 (suc k) HopfMap)
        ≡ I.Maps.pack (suc (k + 2)) (suc (k + 1)) (η k)
      same z = refl
      same (suc k) = cong I.Maps.step (same k)

      compare : η 34 ≡ raise 2 1 35 HopfMap
      compare = sym (I.Maps.unpack 37 36 _ _ (same 34))

      contraction : suspMap 36 W ≡ const∙ _ _
      contraction = WhiteheadContraction.At.contraction 17 17 (idfun∙ _) (idfun∙ _)

      cover : Covers F
      cover = compose (raise 33 15 2) (suspMap 35)
        (compose (suspMap 33) (suspMap 34) (Cover.At.cover 33 (normalize 33) sixteen)
          (Cover.At.cover 34 (normalize 34) seventeen)) (Cover.At.cover 35 (normalize 35) next)

      projects : (x : fst A₁₆) → ST.map F x ≡ fst rise x
      projects = ST.elim (λ _ → ST.isSetPathImplicit) λ g → refl

    module Swap (g : S₊∙ 34 →∙ S₊∙ 16) = Sign.Square.At 2 0 33 15 HopfMap g refl refl refl refl
      (fst (Along.ordinary 2 1 34 HopfMap)) (fst (Along.ordinary 2 1 16 HopfMap)) refl refl
      85 40 refl refl

    abstract
      lift-track : (g : S₊∙ 34 →∙ S₊∙ 16) → F g ≡ W → ST.∥ Null ∥₂
      lift-track g p = ST.map (λ q → cong₂ _∘∙_ (sym p) compare
        ∙ q ∙ cong (α ∘∙_) (cong (suspMap 36) p ∙ contraction)
        ∙ snd (post∘∙ (S₊∙ 38) α))
        (Swap.track g (normalize-many 2 1 35 HopfMap) (normalize-many 2 1 17 HopfMap))

  abstract
    chosen : ST.∥ W ∘∙ η 34 ≡ const∙ _ _ ∥₂
    chosen = At.choose F cover ST.squash₂ W lift-track generator (projects generator ∙ fst marked)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import ChosenCharts using (C)
open import LowProducts using (η)
open import StableStems.ClassicalLow using (first-at-one)
open import ThreeByThree using (Period)
open import TwentyUpperParity
open import TwentyUpperIntegral using (upper)
open import TwentyMiddleLift using (Model; order; up; module Coordinates)
open TwentyMiddleTrack using (chosen)

open IsGroupHom

private
  module A = GroupStr (snd A₁₉)
  module B = GroupStr (snd A₂₀)
  module D = GroupStr (snd Stable)
  module P = GroupStr (snd Nineteen.Z)
  abstract
    normalize : (x : fst A₂₀) → fst H₂₀ x ≡ High.one →
      Σ[ z ∈ fst A₂₀ ] fst E₂₀ z ≡ w
    normalize x t =
      let y , _ , p = Lower.lift (fst up x)
          z = x B.· fst E₁₉ (A.inv y)
      in z , sym (retEq (fst Upper.equiv) (fst E₂₀ z))
        ∙ cong (invEq (fst Upper.equiv)) (≡-×
          (Read.Descend.triangle z ∙ pres· (snd H₂₀) x _
            ∙ cong₂ P._·_ t (Nineteen.suspends (A.inv y)) ∙ P.·IdR _)
          (pres· (snd up) x _ ∙ cong (fst up x D.·_) (presinv (snd stable) y
            ∙ cong D.inv p) ∙ D.·InvR _))
        ∙ upper

    marked : Σ[ z ∈ fst A₂₀ ] fst E₂₀ z ≡ w
    marked =
      let x , q = JamesTrackImage.At.lift 17 36 (16 , refl) (15 , refl) (η 34) chosen
      in normalize x (q ∙ sym (first-at-one 34))

axis : fst A₂₀
axis = fst marked

suspends : fst E₂₀ axis ≡ w
suspends = snd marked

twice : Period 2 A₂₀ axis
twice = order axis suspends

module With (e : GroupEquiv (C 24) Stable) where
  open Coordinates.StableChart axis suspends e public
