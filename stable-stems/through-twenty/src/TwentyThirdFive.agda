{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyThirdFive where

-- The bottom two remaining groups on the twentieth diagonal
-- have no five-primary torsion. The prime-to-five sixth stem
-- supplies the last gap, and the graph supplies the last test.

private module LengthFiveFinal where
  -- The final vanishing test for S³ in stem twenty.
  -- The symmetric orbit argument replaces the former requirement
  -- that all sections be detected over the bottom sphere.

  private module EMExponent where
    -- The exponent of the coefficients kills all loops in a cochain
    -- space, coherently before passing to cohomology classes.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-suc)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.Truncation as T
    import Cubical.HITs.PropositionalTruncation as P
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const; ΩfunExtIso)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties
      using (EM→ΩEM+1; EM≃ΩEM+1; EM→ΩEM+1-hom; EM→ΩEM+1-0ₖ; isConnectedEM; isHomogeneousEM)
    open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; cong₂+₁; cong₂+₂)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import LoopDetection using (Killed)
    import CoprimeLoops
    import LoopMultiple
    import LoopFullyFaithful

    private
      abstract
        by : (n : ℕ) (Y : Pointed₀) → isConnected (2 + n) (typ Y) →
          isOfHLevel (3 + n) (typ Y) → (u : Y →∙ Y) →
          ((p : typ (Ω Y)) → cong (fst u) p ≡ refl) → (y : typ Y) → fst u y ≡ pt Y
        by zero Y d j u t y = sym (P.rec→Set (j _ _) (cong (fst u)) agree
          (invEq T.propTrunc≃Trunc1 (fst (isConnectedPath 1 d (pt Y) y)))) ∙ snd u
          where
          agree : {x : typ Y} (l r : pt Y ≡ x) → cong (fst u) l ≡ cong (fst u) r
          agree l r = rUnit _ ∙ cong (cong (fst u) l ∙_) (sym (lCancel (cong (fst u) r)))
            ∙ assoc _ _ _ ∙ cong (_∙ cong (fst u) r) (sym (cong-∙ (fst u) l (sym r)) ∙ t (l ∙ sym r))
            ∙ sym (lUnit _)
        by (suc n) Y d j u t y = cong (λ z → fst z y) (sym (retEq e u) ∙ cong (invEq e)
          ((→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p →
            cong (λ q → sym (snd u) ∙∙ q ∙∙ snd u) (t p) ∙
            ∙∙lCancel (snd u))) ∙ sym Ω→const) ∙ retEq e _)
          where
          gap : n + (4 + n) ≡ 2 + (suc n + suc n)
          gap = +-comm n (4 + n) ∙ cong (λ z → 3 + z) (sym (+-suc n n))
          e : (Y →∙ Y) ≃ (Ω Y →∙ Ω Y)
          e = Ω→ , LoopFullyFaithful.For.loop n Y d (4 + n) Y (n , gap) j

    module At (A : AbGroup ℓ-zero) where
      module M = CoprimeLoops.At A using (module M; G)
      open M using (G)
      open M.M using (scale)
      private
        at-zero : (k : ℕ) (x : fst G) → scale k 0 x ≡ pos (suc k) ℤ[ G ]· x
        at-zero zero x = sym (G.·IdR x)
        at-zero (suc k) x = cong (x G.·_) (at-zero k x)

        unit : (n : ℕ) → _+ₖ_ {G = A} {suc n} (0ₖ _) (0ₖ _) ≡ 0ₖ _
        unit zero = refl
        unit (suc n) = refl

        pair : (n : ℕ) → (p q : typ (Ω (EM∙ A (suc n)))) →
          PathP (λ i → unit n i ≡ unit n i) (cong₂ (_+ₖ_ {G = A} {suc n}) p q) (p ∙ q)
        pair zero p q = cong₂+₁ p q
        pair (suc n) p q = cong₂+₂ n p q

        point : (k n : ℕ) → scale k (suc n) (0ₖ (suc n)) ≡ 0ₖ (suc n)
        point zero n = refl
        point (suc k) n = cong (_+ₖ_ {G = A} {suc n} (0ₖ _)) (point k n) ∙ unit n

        law : (k n : ℕ) (x : EM A n) → PathP (λ i → point k n i ≡ point k n i)
          (cong (scale k (suc n)) (EM→ΩEM+1 n x)) (EM→ΩEM+1 n (scale k n x))
        law zero n x = refl
        law (suc k) n x = compPathP' {B = λ z → z ≡ z} {p = cong (_+ₖ_ {G = A} {suc n} (0ₖ _)) (point k n)} {q = unit n}
          (λ i → cong₂ (_+ₖ_ {G = A} {suc n}) (EM→ΩEM+1 n x) (law k n x i))
          (pair n (EM→ΩEM+1 n x) (EM→ΩEM+1 n (scale k n x)) ▷ sym (EM→ΩEM+1-hom n x _))

      module K (k : ℕ) (h : Killed (suc k) G) where
        abstract
          scale-zero : (n : ℕ) (x : EM A n) → scale k n x ≡ 0ₖ n
          scale-zero zero x = at-zero k x ∙ h x
          scale-zero (suc n) = by n (EM∙ A (suc n)) (isConnectedEM _) (hLevelEM A _)
            (scale k (suc n) , point k n) trivial
            where
            e : EM A n ≃ typ (Ω (EM∙ A (suc n)))
            e = EM≃ΩEM+1 {G = A} n
            on : (x : EM A n) → cong (scale k (suc n)) (fst e x) ≡ refl
            on x = transport (λ i → Path (point k n (~ i) ≡ point k n (~ i)) (law k n x (~ i)) refl)
              (cong (fst e) (scale-zero n x) ∙ EM→ΩEM+1-0ₖ n)
            trivial : (p : typ (Ω (EM∙ A (suc n)))) → cong (scale k (suc n)) p ≡ refl
            trivial p = cong (cong (scale k (suc n))) (sym (secEq e p)) ∙ on (invEq e p)

        module Loops (n : ℕ) where
          Z = EM∙ A (suc n)
          e = EM≃ΩEM+1 {G = A} n
          module L = LoopMultiple.On Z

          private
            action : (j : ℕ) (x : EM A n) → fst (L.pow (suc j)) (fst e x) ≡ fst e (scale j n x)
            action zero x = sym (rUnit _)
            action (suc j) x = cong (fst e x ∙_) (action j x) ∙ sym (EM→ΩEM+1-hom n x _)

          abstract
            vanish : (p : typ (Ω Z)) → fst (L.pow (suc k)) p ≡ refl
            vanish p = cong (fst (L.pow (suc k))) (sym (secEq e p)) ∙ action k (invEq e p)
              ∙ cong (fst e) (scale-zero n (invEq e p)) ∙ EM→ΩEM+1-0ₖ n

          module Maps (X : Pointed₀) where
            Y = (X →∙ Z ∙)
            module R = LoopMultiple.On Y
            u = ΩfunExtIso X Z
            private
              eval : typ X → typ Y → typ Z
              eval x f = fst f x

              read : (j : ℕ) (p : typ (Ω Y)) (x : typ X) →
                cong (eval x) (fst (R.pow j) p) ≡ fst (L.pow j) (cong (eval x) p)
              read zero p x = refl
              read (suc j) p x = cong-∙ (eval x) p (fst (R.pow j) p)
                ∙ cong (cong (eval x) p ∙_) (read j p x)

            abstract
              zero-power : (p : typ (Ω Y)) → fst (R.pow (suc k)) p ≡ refl
              zero-power p = isoFunInjective u _ _
                (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → read (suc k) p x ∙ vanish _))

  module FifthFibreShort where

    -- The length-two word comparison gives mod-five acyclicity
    -- through degree seven in the double-suspension fibre over S³.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
    open import LoopDetection using (Mod)
    open import StemSeven.TorsionTransfer using (inverse)
    open import FibreCohomology using (fibre)
    open import FiveResidual using (F; j)
    open import LengthFive using (c)
    import OddWordRange
    import WordTest

    private
      module A = OddWordRange.At 3 0 5 tt

    abstract
      bottom : Mod 5 F 7
      bottom H k = fibre (fst j) (isConnectedSubtr 3 1 (isConnectedPath 4 c _ _)) H 7
        (isEquiv→isEmbedding (WordTest.On.restriction A.S.X A.A.W.c H 8
          (A.A.W.At.R.H.promote H 12 (A.test (OddWordRange.one (inverse 5 2 3 1 refl)) H k)))) _

  module LastGraphColumn where

    -- The column in degree 27 is connected. Propagating the lower
    -- columns also controls four loops of the graph in degree 28.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
    open import LoopDetection using (Killed)
    open import ColumnShift using (Connected; move)
    open import LengthFive using (X; U; R; B; c; S)
    import OddJames
    import HigherColumn
    import GraphEdge

    import NextGraphColumn

    module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
      module Q = NextGraphColumn.At A h

      Y = EM∙ A 27
      Z = EM∙ A 28
      module P = Q.G.A.A.At.A.W Y using (compare)
      M = const∙ B (Ω Y)
      private
        y₂₆ : EM∙ A 26 ≡ Ω Y
        y₂₆ = EM≃ΩEM+1∙ 26
        y₂₅ : EM∙ A 25 ≡ Ω (Ω Y)
        y₂₅ = EM≃ΩEM+1∙ 25 ∙ cong Ω y₂₆

        abstract
          domain : Connected (U → R →∙ Y)
          domain = subst (λ W → Connected (U → W)) (sym (OddJames.On.sphere A 5 22))
            (Q.Q.Q.R₀.L.away 5 1 1 refl)

          loops : Connected (M ≡ M)
          loops = GraphEdge.along (isoToEquiv (invIso (ΩfunExtIso B (Ω Y))))
            (subst (λ W → Connected (B →∙ W)) y₂₅ (isOfHLevelRespectEquiv 0
              (fst (coHom≅coHomRed 24 A B)) (Q.Q.Q.R₀.L.away 6 0 2 refl)))

          connected : Connected (Q.G.C Y)
          connected = HigherColumn.connected P.compare (λ _ → const∙ _ _) M
            (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ _ → sym (rUnit _))) domain loops

        Loops : ℕ → Pointed₀ → Type
        Loops k W = Connected (typ ((Ω^ k) W))
        graph : ℕ → Pointed₀
        graph n = Q.G.C (EM∙ A n) , Q.G.base (EM∙ A n)

        abstract
          step : (k n : ℕ) → Connected (typ (graph n)) → Loops k (graph n) →
            Loops k (Ω (graph (suc n)))
          step k n i j = subst (Loops k) (sym (ua∙ {A = Ω (graph (suc n))}
              {B = typ (graph n) , fst e refl} e refl))
            (move i (pt (graph n)) (λ y → Loops k (typ (graph n) , y)) (λ _ → isPropIsContr) j _)
            where
            e : typ (Ω (graph (suc n))) ≃ typ (graph n)
            e = subst (λ W → typ (Ω (graph (suc n))) ≃ Q.G.C W)
              (sym (EM≃ΩEM+1∙ n)) (Q.G.loops (EM∙ A (suc n)))

      abstract
        connected₂₇ : Connected (Q.G.C Y)
        connected₂₇ = connected

        height : isOfHLevel 8 (Q.G.C Y)
        height = isOfHLevelΩ→isOfHLevel 6 (move connected (Q.G.base Y)
          (λ p → isOfHLevel 7 (p ≡ p)) (λ _ → isPropIsOfHLevel 7)
          (isOfHLevelRespectEquiv 7 (invEquiv (Q.G.loops Y))
            (subst (λ W → isOfHLevel 7 (Q.G.C W)) y₂₆ Q.height)))

        fourth : Connected (typ ((Ω^ 4) (Q.G.C Z , Q.G.base Z)))
        fourth = step 3 27 connected (step 2 26 Q.connected
          (step 1 25 Q.Q.connected₂₅ (step 0 24 Q.Q.connected₂₄ Q.Q.connected₂₄)))

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
  open import LoopDetection using (Killed)
  open import StemSeven.TorsionTransfer using (inverse)
  open import ColumnShift using (Connected)
  open import LengthFive using (X; c)
  open import FiveResidual using (F; Ω₄)
  open import LengthFiveClear using (Period)
  open import PrimeSectionRestriction using (Exponent)
  import LoopOrbitSections
  open LoopOrbitSections.Family using (Double)

  import GraphEdge
  import GraphLoop
  import SecondGraphRange
  import ThreeTranslation
  import CoprimeLoops

  module At (A : AbGroup ℓ-zero) (h : Killed 5 (AbGroup→Group A)) where
    module Q = LastGraphColumn.At A h
    module G = GraphLoop.At X c using (C; base; loops)

    private
      module Above (n : ℕ) (b : Connected (G.C (EM∙ A (7 + n))))
        (height : isOfHLevel 8 (G.C (EM∙ A (7 + n)))) where
        Z = EM∙ A (8 + n)
        Y = EM∙ A (7 + n)
        module D = SecondGraphRange.At Z (1 + n) (hLevelEM A (8 + n)) using (module With; M; V)
        V = (F →∙ EM∙ A (3 + n) ∙)
        y : Y ≡ Ω Z
        y = EM≃ΩEM+1∙ (7 + n)
        upper : EM∙ A (4 + n) ≡ Ω₄ Z
        upper = EM≃ΩEM+1∙ (4 + n) ∙ cong Ω (EM≃ΩEM+1∙ (5 + n)
          ∙ cong Ω (EM≃ΩEM+1∙ (6 + n) ∙ cong Ω y))
        shift : EM∙ A (3 + n) ≡ Ω (Ω₄ Z)
        shift = EM≃ΩEM+1∙ (3 + n) ∙ cong Ω upper
        v : V ≡ D.V
        v = cong (λ W → (F →∙ W ∙)) shift
        m : (F →∙ EM∙ A (4 + n) ∙) ≡ D.M
        m = cong (λ W → (F →∙ W ∙)) upper

        abstract
          ready : Connected (G.base Z ≡ G.base Z)
          ready = GraphEdge.along (invEquiv (G.loops Z)) (subst (λ W → Connected (G.C W)) y b)

          level : isOfHLevel 8 (G.base Z ≡ G.base Z)
          level = isOfHLevelRespectEquiv 8 (invEquiv (G.loops Z)) (subst (λ W → isOfHLevel 8 (G.C W)) y height)

          vanish : Period → Connected (typ ((Ω^ 4) (G.C Z , G.base Z))) → Connected (F →∙ EM∙ A (3 + n))
          vanish per r = subst (λ W → Connected (typ W)) (sym v)
            (D.With.conclude 24 ThreeTranslation.homogeneous (ThreeTranslation.period per)
              (G.base Z) ready level r (subst (CoprimeLoops.Cancel 24 1) v
                (CoprimeLoops.cohomology F A 5 23 (3 + n) 1 h (inverse 5 24 4 19 refl)))
              (subst Double m (CoprimeLoops.Maps.lift F (EM∙ A (4 + n)) 2
                (CoprimeLoops.At.Loops.invert A (3 + n) 5 1 h (inverse 5 2 3 1 refl))))
              5 FifthFibreShort.bottom (subst (Exponent 5) v
                (EMExponent.At.K.Loops.Maps.zero-power A 4 h (2 + n) F)))

    abstract
      twenty-three : Period → Connected (F →∙ EM∙ A 23)
      twenty-three per = Above.vanish 20 Q.connected₂₇ Q.height per Q.fourth

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import FiveDoubleCore using (gap; module U)
open import LengthFiveClear using (Period)
open import MultipleLift using (Divides)
open import FiveResidual using (F)
open import OddSphereFiniteness using (module Odd)
open import EtaSquareGroup using (five-three)
import FiveHopfCone as Cone
import FiveConeGaps as More
import FiveUpperResidual as Row

import NineteenFive as Lower
import TwentyFive
import TwentyEvenFive
import FiniteCancellation
import UnstableInduction as Groups

private
  period : Period
  period = Chart.period 23 _ (third-stem 0)
  low = Chart.period 1 _ five-three
  module Last = Lower.Eighteen.B.Further Lower.Eighteen.three Lower.divide (gap 22 More.twenty-seven)
    (Row.extended period low Cone.all Cone.all-next More.clear More.clear₂ More.clear₃)
    using (module Final)
  module End = Last.Final Lower.three TwentyFive.divide (gap 23 More.twenty-eight)
    (Row.through period low Cone.all Cone.all-next More.clear More.clear₂ More.clear₃ More.clear₄
      (λ A h → LengthFiveFinal.At.twenty-three A h period)) using (boundary₂₂; lift₂₂; source₂₂)

abstract
  boundary : Divisible 5 (π'Gr 22 F)
  boundary = End.boundary₂₂

  lifts : Divides 5 (U.At.E 22)
  lifts = End.lift₂₂

  source : Divisible 5 (π'Gr 22 (S₊∙ 3))
  source = End.source₂₂

  three : Free 5 (π'Gr 22 (S₊∙ 3))
  three = FiniteCancellation.At.cancel (Groups.At.G 1 20) 5 (Odd.generated 0 19) source

  four : Free 5 (π'Gr 23 (S₊∙ 4))
  four = TwentyEvenFive.from-three three
