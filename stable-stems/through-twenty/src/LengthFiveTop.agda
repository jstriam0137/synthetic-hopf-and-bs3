{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LengthFiveTop where

-- Vanishing of H²⁰ on the double suspension fibre. The finite
-- covering hypothesis is on H¹⁷, the first exceptional coefficient.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
import Cubical.HITs.SetTruncation as ST

private module GraphBalance where
  -- The next double-suspension obstruction lies at the first
  -- dimension where evaluation on word sections can fail to be
  -- onto. Compare the kernels after restriction to S⁴ and S³.

  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Functions.Surjection using (isSurjection)
  open import Cubical.Homotopy.Connected

  private module ShiftedSections where
    -- Restriction to bottom spheres in the fifth truncation level.
    -- The two evaluations are separated by a single loop.

    open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
    open import ColumnShift using (Connected; by-equiv)

    private module BalancedSections where
      -- For sections over S⁴ and S³ with successive loop fibres, the
      -- first evaluation bounds the size of the second evaluation's
      -- domain by the size of its kernel. Finite cancellation forces
      -- the second evaluation to vanish on components.
      open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
      open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; iso)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.HITs.Sn using (S₊; sphereConnected)
      open import Cubical.HITs.Susp using (north)
      open import FiniteSurjections using (Covered; via)
      import SuspensionSections
      import FiniteSectionTest

      module At (P : S₊ 4 → Type) (s : (x : S₊ 4) → P x)
                (Q : S₊ 3 → Type) (t : (x : S₊ 3) → Q x) where
        S = (x : S₊ 4) → P x
        T = (x : S₊ 3) → Q x
        a : S → P north
        a u = u north
        b : T → Q north
        b v = v north
        W : S₊ 3 → Type
        W x = typ ((Ω^ 3) (Q x , t x))
        private
          sections : Iso (typ ((Ω^ 3) (T , t))) ((x : S₊ 3) → W x)
          Iso.fun sections p x i j k = p i j k x
          Iso.inv sections q i j k x = q x i j k
          Iso.sec sections _ = refl
          Iso.ret sections _ = refl

          low : fiber b (b t) ≃ W north
          low = SuspensionSections.sphere 1 Q t

          abstract
            evaluate : ((x : S₊ 3) → isOfHLevel 5 (Q x)) → ((x : S₊ 3) → W x) ≃ W north
            evaluate h = compEquiv (_ , elim.isEquivPrecompose (λ _ → north) 2
              (λ x → W x , h x _ _ _ _ _ _) (isConnectedPoint 2
                (isConnectedSubtr 3 1 (sphereConnected 3)) north))
              (isoToEquiv (iso (λ v → v tt) (λ v _ → v) (λ _ → refl) (λ _ → refl)))

        module With (m : T ≃ (a s ≡ a s)) (h : (x : S₊ 3) → isOfHLevel 5 (Q x)) where
          private
            point : (T , t) ≡ Ω (P north , a s)
            point = ua∙ {A = T , t} {B = (a s ≡ a s) , fst m t} m refl ∙ isHomogeneousPath _ _ refl

            outer : fiber a (a s) ≃ fiber b (b t)
            outer = compEquiv (SuspensionSections.sphere 2 P s)
              (compEquiv (pathToEquiv λ i → typ ((Ω^ 3) (point (~ i))))
                (compEquiv (isoToEquiv sections) (compEquiv (evaluate h) (invEquiv low))))

          abstract
            conclude : Connected (s ≡ s) → Connected (b t ≡ b t)
              → Covered ST.∥ W north ∥₂ → isSurjection b → Connected (Q north)
            conclude l r k = FiniteSectionTest.Test.connected a b s t m outer l r
              (via (ST.map _ , by-equiv _ (snd (invEquiv low))) k)

    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
    open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.Truncation as T
    open import FiniteSurjections using (Covered)
    import SectionDimension

    abstract
      height : {B : Type} (b : B) (X : B → Type) (s : (x : B) → X x)
        → isConnected 4 B → isHomogeneous (X b , s b) → (n : ℕ)
        → ((x : B) → isOfHLevel (5 + n) (X x))
        → isOfHLevel 5 ((x : B) → X x) → (x : B) → isOfHLevel 5 (X x)
      height {B} b X s c h n u t x = T.rec (isProp→isOfHLevelSuc 2 (isPropIsOfHLevel 5))
        (λ p → subst (λ y → isOfHLevel 5 (X y)) p first)
        (fst (isConnectedPath 3 c b x))
        where
        all : isOfHLevel 4 ((x : B) → s x ≡ s x)
        all = isOfHLevelRetractFromIso 4 (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)) (t s s)
        centre : isOfHLevel 4 (s b ≡ s b)
        centre = SectionDimension.At.height b (λ x → s x ≡ s x) (λ _ → refl) c
          (isHomogeneousPath _ _) n (λ x → u x _ _) all b
        first : isOfHLevel 5 (X b)
        first = isOfHLevelΩ→isOfHLevel 3 λ y → subst (λ Y → isOfHLevel 4 (typ (Ω Y))) (h y) centre

    module At (B D : Pointed₀)
        (u : S₊∙ 4 →∙ B) (v : S₊∙ 3 →∙ D)
        (c : isConnected 4 (typ B)) (d : isConnected 4 (typ D))
        (f : isConnectedFun 5 (fst u)) (g : isConnectedFun 5 (fst v))
        (P : typ B → Type) (s : (x : typ B) → P x)
        (Q : typ D → Type) (t : (x : typ D) → Q x)
        (q : isHomogeneous (Q (pt D) , t (pt D)))
        (e : ((x : typ D) → Q x) ≃ (s (pt B) ≡ s (pt B)))
        (n : ℕ) (a : (x : typ B) → isOfHLevel (5 + n) (s x ≡ s x))
        (b : (x : typ D) → isOfHLevel (5 + n) (Q x))
        (h : isOfHLevel 5 (s ≡ s)) where
      module A = BalancedSections.At (P ∘ fst u) (s ∘ fst u) (Q ∘ fst v) (t ∘ fst v)
      private
        R : typ B → Type
        R x = s x ≡ s x
        pack : (s ≡ s) ≃ ((x : typ B) → R x)
        pack = isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))

        abstract
          top : (x : typ B) → isOfHLevel 5 (R x)
          top = height (pt B) R (λ _ → refl) c (isHomogeneousPath _ _) n a
            (isOfHLevelRespectEquiv 5 pack h)

          bottom : (x : typ D) → isOfHLevel 5 (Q x)
          bottom = height (pt D) Q t d q n b (isOfHLevelRespectEquiv 5 (invEquiv e) (top (pt B)))

          middle : A.T ≃ (s (fst u (pt (S₊∙ 4))) ≡ s (fst u (pt (S₊∙ 4))))
          middle = compEquiv (invEquiv (_ , elim.isEquivPrecompose (fst v) 5
            (λ x → Q x , bottom x) g)) (compEquiv e (pathToEquiv (cong R (sym (snd u)))))

          upper : (s ≡ s) ≃ ((s ∘ fst u) ≡ (s ∘ fst u))
          upper = compEquiv pack (compEquiv
            (_ , elim.isEquivPrecompose (fst u) 5 (λ x → R x , top x) f)
            (isoToEquiv (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl))))

      abstract
        conclude : Connected (s ≡ s) → Connected (t (pt D) ≡ t (pt D))
          → Covered ST.∥ typ ((Ω^ 3) (Q (pt D) , t (pt D))) ∥₂
          → isSurjection A.b → Connected (Q (pt D))
        conclude i j k l = subst (λ x → Connected (Q x)) (snd v)
          (A.With.conclude middle (bottom ∘ fst v)
            (isOfHLevelRespectEquiv 0 (ST.map _ , by-equiv _ (snd upper)) i)
            (subst (λ x → Connected (t x ≡ t x)) (sym (snd v)) j)
            (subst (λ x → Covered ST.∥ typ ((Ω^ 3) (Q x , t x)) ∥₂) (sym (snd v)) k) l)

  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.Equiv.Properties using (congEquiv)
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (toSuspPointed)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import ColumnShift using (Connected)
  open import LoopDetection using (Killed)
  open import CoprimeLoops using (Cancel)
  open import FiniteSurjections using (Covered)
  import GraphTrace
  import GraphEdge

  import FibreTranslation

  X = S₊∙ 3
  S = S₊∙ 4
  R = S₊∙ 5
  B = Ω R
  D = Ω B
  u = toSuspPointed S
  c = isConnectedPath 5 (sphereConnected 5) (pt R) (pt R)
  module G = GraphTrace.On X c using (module At; c₄)

  module At (Z : Pointed₀) (n : ℕ) (h : isOfHLevel (6 + n) (typ Z)) where
    module A = G.At Z
    open A using (C; Y; L; view; middle; module H)
    open A.A using (j)
    open A.A.W using (read)
    V = (H.F →∙ Ω (Ω (Ω L)) ∙)
    private
      P : typ B → Type
      P x = fiber (read x) (read x (A.s x))
      E : Type → Type
      E W = let b : Σ[ a ∈ typ L ] (W → a ≡ pt L)
                b = pt L , (λ _ → refl)
            in typ ((Ω^ 2) (_ , b))
      Q : typ D → Type
      Q x = E (fiber (fst j) x)
      t : (x : typ D) → Q x
      t _ = refl
      T = (x : typ D) → Q x
      W : Pointed₀
      W = H.Here , refl
      M = (H.F →∙ Ω (Ω L) ∙)

      abstract
        first : isConnectedFun 5 (fst u)
        first = isConnectedFunSubtr 5 3 _ (isConnectedσ 3 {A = S} (sphereConnected 4))

        second : isConnectedFun 5 (fst j)
        second = isConnectedComp _ _ 5
          (isConnectedΩ→ 5 u (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = S} (sphereConnected 4))))
          (isConnectedFunSubtr 5 1 _ (isConnectedσ 2 {A = X} (sphereConnected 3)))

        here : M ≡ W
        here = ua∙ {A = M} {B = H.Here , fst H.local (pt M)} H.local refl ∙ isHomogeneousPath _ _ refl

        base : V ≡ Ω W
        base = sym (ua∙ {A = Ω M} {B = V} (isoToEquiv (ΩfunExtIso H.F (Ω (Ω L)))) refl)
          ∙ cong Ω here

        bound : (x : typ B) → isOfHLevel (6 + n) (P x)
        bound x = isOfHLevelΣ l (isOfHLevelΣ l vals (λ _ → isOfHLevelPath l y _ _))
          λ _ → isOfHLevelPath l (isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _)) _ _
          where
          l : ℕ
          l = 6 + n
          y : isOfHLevel l (typ Y)
          y = isOfHLevelPath l h (pt Z) (pt Z)
          vals : isOfHLevel l A.T
          vals = isOfHLevelΣ l (isOfHLevelΠ l (λ _ → h))
            (λ _ → isOfHLevelPath l h _ _)

        below : (x : typ D) → isOfHLevel (5 + n) (Q x)
        below x = isOfHLevelPath l (isOfHLevelΣ l y (λ _ → isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _))) (H.d x) (H.d x) refl refl
          where
          l : ℕ
          l = 6 + n
          y : isOfHLevel l (typ L)
          y = isOfHLevelPath l (isOfHLevelPath l h _ _) _ _

      module Under (w : C) where
        s = fst view w
        z : H.S
        z _ = refl
        abstract
          section : (w ≡ w) ≃ (s ≡ s)
          section = congEquiv view
          bridge : T ≃ (s refl ≡ s refl)
          bridge = compEquiv (isoToEquiv (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)))
            (compEquiv (congEquiv {x = z} {y = z} middle)
              (pathToEquiv λ i → typ (Ω (rotate i))))
            where
            rotate : Path Pointed₀ (A.Component , fst middle z) (A.Component , s refl)
            rotate = sym (A.Q.homogeneous _) ∙ A.Q.homogeneous _

        module Test = ShiftedSections.At B D u j G.c₄ (isConnectedPath 4 c _ _) first second
          P s Q t (isHomogeneousPath _ _) bridge n (λ x → bound x _ _) below

    module With (k : ℕ) (xh : isHomogeneous X) (period : Killed k (π'Gr 2 (X →∙ D ∙))) where
      private
        module F = FibreTranslation.On 1 k {Y = D} xh (isHomogeneousPath _ _) (fst j) using (extend; y₀)
        gate : Cancel k 1 V → (z : Q F.y₀) → Cancel k 1 (Q F.y₀ , z)
        gate e z = subst (Cancel k 1) (base
          ∙ cong {B = λ _ → Pointed₀} (λ x → Q x , t x) (sym (snd j)) ∙ isHomogeneousPath _ _ z) e

      abstract
        conclude : (w : C) → Connected (w ≡ w) → isOfHLevel 5 (w ≡ w)
          → Cancel k 1 V → Connected (typ (Ω V)) → Covered ST.∥ typ ((Ω^ 3) V) ∥₂
          → Connected (typ V)
        conclude w i a e l r = subst (λ Z → Connected (typ Z)) (sym base)
          (Under.Test.conclude w (isOfHLevelRespectEquiv 5 (Under.section w) a)
            (GraphEdge.along (Under.section w) i)
            (subst (λ Z → Connected (typ (Ω Z))) base l)
            (subst (λ Z → Covered ST.∥ typ ((Ω^ 3) Z) ∥₂) base r)
            (λ z → F.extend period E z (gate e z)))

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (inverse)
open import ColumnShift using (Connected)
open import LengthFive using (X; U; R; B; c)
open import FiveResidual using (F; Ω₄)
open import LengthFiveClear using (Period; module With)
open import FiniteSurjections using (Covered)
import OddJames
import LengthFiveTest
import HigherColumn
import GraphEdge
import GraphLoop

import ThreeTranslation
import CoprimeLoops

private
  maps : (Y : Pointed₀) → Ω (F →∙ Y ∙) ≡ (F →∙ Ω Y ∙)
  maps Y = ua∙ {A = Ω (F →∙ Y ∙)} {B = (F →∙ Ω Y ∙)} (isoToEquiv (ΩfunExtIso F Y)) refl

module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
  Z = EM∙ A 25
  Y = EM∙ A 24
  module Q = LengthFiveTest.Test A h
  private
    module G = GraphLoop.At X c using (module A; C; base; height; loops)
    module D = GraphBalance.At Z 21 (hLevelEM A 25)
  module P = G.A.A.At.A.W Y using (compare)
  M = const∙ B (Ω Y)
  U₀ = EM∙ A 20
  V₀ = (F →∙ U₀ ∙)
  Small = Covered ST.∥ F →∙ EM∙ A 17 ∥₂

  private
    y₂₄ : Y ≡ Ω Z
    y₂₄ = EM≃ΩEM+1∙ 24
    y₂₃ : EM∙ A 23 ≡ Ω Y
    y₂₃ = EM≃ΩEM+1∙ 23
    y₂₂ : EM∙ A 22 ≡ Ω (Ω Y)
    y₂₂ = EM≃ΩEM+1∙ 22 ∙ cong Ω y₂₃
    y₂₁ : EM∙ A 21 ≡ Ω (Ω (Ω Y))
    y₂₁ = EM≃ΩEM+1∙ 21 ∙ cong Ω y₂₂
    y₂₀ : EM∙ A 20 ≡ Ω (Ω₄ Z)
    y₂₀ = EM≃ΩEM+1∙ 20 ∙ cong Ω y₂₁ ∙ cong Ω₄ y₂₄
    v : V₀ ≡ D.V
    v = cong (λ W → (F →∙ W ∙)) y₂₀

    descent : (j : ℕ) → Ω (F →∙ EM∙ A (Cubical.Data.Nat.suc j) ∙) ≡ (F →∙ EM∙ A j ∙)
    descent j = maps _ ∙ cong (λ W → (F →∙ W ∙)) (sym (EM≃ΩEM+1∙ j))

    abstract
      domain : Connected (U → R →∙ Y)
      domain = subst (λ W → Connected (U → W)) (sym (OddJames.On.sphere A 5 19))
        (Q.R₀.L.away 4 2 0 refl)

      loops : Connected (M ≡ M)
      loops = GraphEdge.along (isoToEquiv (invIso (ΩfunExtIso B (Ω Y))))
        (subst (λ W → Connected (B →∙ W)) y₂₂ (isOfHLevelRespectEquiv 0
          (fst (coHom≅coHomRed 21 A B)) (Q.R₀.L.away 5 1 1 refl)))

      connected : Connected (G.C Y)
      connected = HigherColumn.connected P.compare (λ _ → const∙ _ _) M
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → sym (rUnit _))) domain loops

      height : isOfHLevel 5 (G.C Y)
      height = G.height Y connected (subst (λ W → isOfHLevel 4 (G.C W)) y₂₃ (With.height A h))

      ready : Connected (G.base Z ≡ G.base Z)
      ready = GraphEdge.along (invEquiv (G.loops Z)) (subst (λ W → Connected (G.C W)) y₂₄ connected)

      level : isOfHLevel 5 (G.base Z ≡ G.base Z)
      level = isOfHLevelRespectEquiv 5 (invEquiv (G.loops Z)) (subst (λ W → isOfHLevel 5 (G.C W)) y₂₄ height)

      short : Period → Connected (typ (Ω D.V))
      short per = subst (λ W → Connected (typ W)) (sym (descent 19) ∙ cong Ω v) (With.vanish A h per)

      finite : Small → Covered ST.∥ typ ((Ω^ 3) D.V) ∥₂
      finite = subst (λ W → Covered ST.∥ typ W ∥₂)
        (sym (cong (Ω^ 2) (descent 19) ∙ cong Ω (descent 18) ∙ descent 17) ∙ cong (Ω^ 3) v)

  abstract
    vanish : Period → Small → Connected (F →∙ EM∙ A 20)
    vanish per k = subst (λ W → Connected (typ W)) (sym v)
      (D.With.conclude 24 ThreeTranslation.homogeneous (ThreeTranslation.period per)
        (G.base Z) ready level (subst (CoprimeLoops.Cancel 24 1) v
          (CoprimeLoops.cohomology F A 5 23 20 1 h (inverse 5 24 4 19 refl))) (short per) (finite k))
