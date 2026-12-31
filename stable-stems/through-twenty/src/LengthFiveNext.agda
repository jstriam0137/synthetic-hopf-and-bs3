{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LengthFiveNext where

-- Vanishing of H²⁰ and H²¹ on the double suspension fibre. Both
-- exceptional degrees below it require finite covers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
import Cubical.HITs.SetTruncation as ST

private module BalancedGraphRange where
  -- The next double-suspension obstruction lies at the first
  -- dimension where evaluation on word sections can fail to be
  -- onto. Compare the kernels after restriction to S⁴ and S³.

  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Functions.Surjection using (isSurjection)
  open import Cubical.Homotopy.Connected

  private module ShiftedSectionRange where
    -- Restriction to bottom spheres in the sixth truncation level.
    -- The two evaluations are separated by a single loop.

    open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
    open import ColumnShift using (Connected; by-equiv)

    private module BalancedSectionRange where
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
            evaluate : ((x : S₊ 3) → isOfHLevel 6 (Q x)) → ((x : S₊ 3) → W x) ≃ W north
            evaluate h = compEquiv (_ , elim.isEquivPrecompose (λ _ → north) 3
              (λ x → W x , h x _ _ _ _ _ _) (isConnectedPoint 3 (sphereConnected 3) north))
              (isoToEquiv (iso (λ v → v tt) (λ v _ → v) (λ _ → refl) (λ _ → refl)))

        module With (m : T ≃ (a s ≡ a s)) (h : (x : S₊ 3) → isOfHLevel 6 (Q x)) where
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
    open import SectionHeight using (height)

    module At (B D : Pointed₀)
        (u : S₊∙ 4 →∙ B) (v : S₊∙ 3 →∙ D)
        (c : isConnected 4 (typ B)) (d : isConnected 4 (typ D))
        (f : isConnectedFun 6 (fst u)) (g : isConnectedFun 6 (fst v))
        (P : typ B → Type) (s : (x : typ B) → P x)
        (Q : typ D → Type) (t : (x : typ D) → Q x)
        (q : isHomogeneous (Q (pt D) , t (pt D)))
        (e : ((x : typ D) → Q x) ≃ (s (pt B) ≡ s (pt B)))
        (n : ℕ) (a : (x : typ B) → isOfHLevel (6 + n) (s x ≡ s x))
        (b : (x : typ D) → isOfHLevel (6 + n) (Q x))
        (h : isOfHLevel 6 (s ≡ s)) where
      module A = BalancedSectionRange.At (P ∘ fst u) (s ∘ fst u) (Q ∘ fst v) (t ∘ fst v)
      private
        R : typ B → Type
        R x = s x ≡ s x
        pack : (s ≡ s) ≃ ((x : typ B) → R x)
        pack = isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))

        abstract
          top : (x : typ B) → isOfHLevel 6 (R x)
          top = height 2 (pt B) R (λ _ → refl) c (isHomogeneousPath _ _) n a
            (isOfHLevelRespectEquiv 6 pack h)

          bottom : (x : typ D) → isOfHLevel 6 (Q x)
          bottom = height 2 (pt D) Q t d q n b (isOfHLevelRespectEquiv 6 (invEquiv e) (top (pt B)))

          middle : A.T ≃ (s (fst u (pt (S₊∙ 4))) ≡ s (fst u (pt (S₊∙ 4))))
          middle = compEquiv (invEquiv (_ , elim.isEquivPrecompose (fst v) 6
            (λ x → Q x , bottom x) g)) (compEquiv e (pathToEquiv (cong R (sym (snd u)))))

          upper : (s ≡ s) ≃ ((s ∘ fst u) ≡ (s ∘ fst u))
          upper = compEquiv pack (compEquiv
            (_ , elim.isEquivPrecompose (fst u) 6 (λ x → R x , top x) f)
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

  module At (Z : Pointed₀) (n : ℕ) (h : isOfHLevel (7 + n) (typ Z)) where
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
        first : isConnectedFun 6 (fst u)
        first = isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = S} (sphereConnected 4))

        second : isConnectedFun 6 (fst j)
        second = isConnectedComp _ _ 6
          (isConnectedΩ→ 6 u (isConnectedFunSubtr 7 1 _ (isConnectedσ 3 {A = S} (sphereConnected 4))))
          (isConnectedσ 2 {A = X} (sphereConnected 3))

        here : M ≡ W
        here = ua∙ {A = M} {B = H.Here , fst H.local (pt M)} H.local refl ∙ isHomogeneousPath _ _ refl

        base : V ≡ Ω W
        base = sym (ua∙ {A = Ω M} {B = V} (isoToEquiv (ΩfunExtIso H.F (Ω (Ω L)))) refl)
          ∙ cong Ω here

        bound : (x : typ B) → isOfHLevel (7 + n) (P x)
        bound x = isOfHLevelΣ l (isOfHLevelΣ l vals (λ _ → isOfHLevelPath l y _ _))
          λ _ → isOfHLevelPath l (isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _)) _ _
          where
          l : ℕ
          l = 7 + n
          y : isOfHLevel l (typ Y)
          y = isOfHLevelPath l h (pt Z) (pt Z)
          vals : isOfHLevel l A.T
          vals = isOfHLevelΣ l (isOfHLevelΠ l (λ _ → h))
            (λ _ → isOfHLevelPath l h _ _)

        below : (x : typ D) → isOfHLevel (6 + n) (Q x)
        below x = isOfHLevelPath l (isOfHLevelΣ l y (λ _ → isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _))) (H.d x) (H.d x) refl refl
          where
          l : ℕ
          l = 7 + n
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

        module Test = ShiftedSectionRange.At B D u j G.c₄ (isConnectedPath 4 c _ _) first second
          P s Q t (isHomogeneousPath _ _) bridge n (λ x → bound x _ _) below

    module With (k : ℕ) (xh : isHomogeneous X) (period : Killed k (π'Gr 2 (X →∙ D ∙))) where
      private
        module F = FibreTranslation.On 1 k {Y = D} xh (isHomogeneousPath _ _) (fst j) using (extend; y₀)
        gate : Cancel k 1 V → (z : Q F.y₀) → Cancel k 1 (Q F.y₀ , z)
        gate e z = subst (Cancel k 1) (base
          ∙ cong {B = λ _ → Pointed₀} (λ x → Q x , t x) (sym (snd j)) ∙ isHomogeneousPath _ _ z) e

      abstract
        conclude : (w : C) → Connected (w ≡ w) → isOfHLevel 6 (w ≡ w)
          → Cancel k 1 V → Connected (typ (Ω V)) → Covered ST.∥ typ ((Ω^ 3) V) ∥₂
          → Connected (typ V)
        conclude w i a e l r = subst (λ Z → Connected (typ Z)) (sym base)
          (Under.Test.conclude w (isOfHLevelRespectEquiv 6 (Under.section w) a)
            (GraphEdge.along (Under.section w) i)
            (subst (λ Z → Connected (typ (Ω Z))) base l)
            (subst (λ Z → Covered ST.∥ typ ((Ω^ 3) Z) ∥₂) base r)
            (λ z → F.extend period E z (gate e z)))

open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (inverse)
open import ColumnShift using (Connected)
open import LengthFive using (X; c)
open import FiveResidual using (F; Ω₄)
open import LengthFiveClear using (Period)
open import FiniteSurjections using (Covered)
import GraphEdge
import GraphLoop

import FifthGraphColumns
import LengthFiveClear
import ThreeTranslation
import CoprimeLoops

private
  maps : (Y : Pointed₀) → Ω (F →∙ Y ∙) ≡ (F →∙ Ω Y ∙)
  maps Y = ua∙ {A = Ω (F →∙ Y ∙)} {B = (F →∙ Ω Y ∙)} (isoToEquiv (ΩfunExtIso F Y)) refl

module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
  module Q = FifthGraphColumns.At A h
  module G = GraphLoop.At X c using (C; base; loops)
  Small : ℕ → Type
  Small n = Covered ST.∥ F →∙ EM∙ A n ∥₂

  private
    descent : (j : ℕ) → Ω (F →∙ EM∙ A (suc j) ∙) ≡ (F →∙ EM∙ A j ∙)
    descent j = maps _ ∙ cong (λ W → (F →∙ W ∙)) (sym (EM≃ΩEM+1∙ j))

    module Above (n : ℕ) (b : Connected (G.C (EM∙ A (7 + n))))
      (height : isOfHLevel 6 (G.C (EM∙ A (7 + n)))) where
      Z = EM∙ A (8 + n)
      Y = EM∙ A (7 + n)
      module D = BalancedGraphRange.At Z (3 + n) (hLevelEM A (8 + n)) using (module With; V)
      V = (F →∙ EM∙ A (3 + n) ∙)
      y : Y ≡ Ω Z
      y = EM≃ΩEM+1∙ (7 + n)
      shift : EM∙ A (3 + n) ≡ Ω (Ω₄ Z)
      shift = EM≃ΩEM+1∙ (3 + n) ∙ cong Ω (EM≃ΩEM+1∙ (4 + n)
        ∙ cong Ω (EM≃ΩEM+1∙ (5 + n) ∙ cong Ω (EM≃ΩEM+1∙ (6 + n)))) ∙ cong Ω₄ y
      v : V ≡ D.V
      v = cong (λ W → (F →∙ W ∙)) shift

      abstract
        ready : Connected (G.base Z ≡ G.base Z)
        ready = GraphEdge.along (invEquiv (G.loops Z)) (subst (λ W → Connected (G.C W)) y b)

        level : isOfHLevel 6 (G.base Z ≡ G.base Z)
        level = isOfHLevelRespectEquiv 6 (invEquiv (G.loops Z)) (subst (λ W → isOfHLevel 6 (G.C W)) y height)

        short : Connected (F →∙ EM∙ A (2 + n)) → Connected (typ (Ω D.V))
        short = subst (λ W → Connected (typ W)) (sym (descent (2 + n)) ∙ cong Ω v)

        finite : Small n → Covered ST.∥ typ ((Ω^ 3) D.V) ∥₂
        finite = subst (λ W → Covered ST.∥ typ W ∥₂)
          (sym (cong (Ω^ 2) (descent (2 + n)) ∙ cong Ω (descent (suc n)) ∙ descent n) ∙ cong (Ω^ 3) v)

        vanish : Period → Connected (F →∙ EM∙ A (2 + n)) → Small n → Connected (F →∙ EM∙ A (3 + n))
        vanish per u k = subst (λ W → Connected (typ W)) (sym v)
          (D.With.conclude 24 ThreeTranslation.homogeneous (ThreeTranslation.period per)
            (G.base Z) ready level (subst (CoprimeLoops.Cancel 24 1) v
              (CoprimeLoops.cohomology F A 5 23 (3 + n) 1 h (inverse 5 24 4 19 refl))) (short u) (finite k))

  abstract
    twenty : Period → Small 17 → Connected (F →∙ EM∙ A 20)
    twenty per = Above.vanish 17 Q.connected₂₄ Q.height₂₄ per (LengthFiveClear.With.vanish A h per)

    twenty-one : Period → Small 17 → Small 18 → Connected (F →∙ EM∙ A 21)
    twenty-one per k = Above.vanish 18 Q.connected₂₅ Q.height₂₅ per (twenty per k)
