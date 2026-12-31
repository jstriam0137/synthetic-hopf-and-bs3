{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdLow where

-- Chosen charts on S² and S³ with factors C₂ × C₄ × C₁₁ × C₃.
-- On S⁴ the quaternionic splitting adds four involutions.

open import Cubical.Foundations.Prelude

private module NineteenThirdChoice where
  -- The old η² coordinate has stable image 4ξ, so the stable binary
  -- coordinates distinguish the two possible halves of each James axis.

  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms

  private module FiniteJointFibre where
    -- A finite fibre can be selected by a homomorphism that detects its
    -- ambiguity. Only the detector's target needs specified coordinates.
    open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; invEquiv; compEquiv)
    open import Cubical.Foundations.HLevels using (isProp×)
    open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
    open import Cubical.Data.Nat using (ℕ; zero; suc)
    open import Cubical.Data.Fin.Base using (Fin; toℕ; toℕ-injective)
    open import Cubical.Data.FinSet.Base using (isFinSet)
    open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet≡)
    open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom)
    import FiniteSelector
    open IsGroupHom

    minimum : {X : Type₀} (key : X → ℕ)
      → ((x y : X) → key x ≡ key y → x ≡ y) → isFinSet X → T.∥ X ∥₁ → X
    minimum key sep (zero , e) h = Empty.rec
      (T.rec2 Empty.isProp⊥ (λ k x → fst k x) e h)
    minimum key sep (suc n , e) h =
      fst (FiniteSelector.Least.At.choose key sep n (T.map (λ k → invEquiv (compEquiv k (SumFin≃Fin (suc n)))) e))

    module At {G B D H : Group₀} (r : GroupHom G B) (d : GroupHom G D)
      (test : GroupHom G H)
      (kernel : (x : fst G) → isInKer r x → isInKer d x → isInKer test x →
        x ≡ GroupStr.1g (snd G)) where
      private
        joint : GroupHom G (DirProd B (DirProd D H))
        joint = (λ x → fst r x , fst d x , fst test x) , makeIsGroupHom λ x y →
          ≡-× (pres· (snd r) x y) (≡-× (pres· (snd d) x y) (pres· (snd test) x y))

        mono : isMono joint
        mono = isInjective→isMono joint λ x h → kernel x (cong fst h)
          (cong (λ u → fst (snd u)) h) (cong (λ u → snd (snd u)) h)

      module AtValues (a : fst B) (b : fst D) where
        Fibre = Σ[ x ∈ fst G ] (fst r x ≡ a) × (fst d x ≡ b)

        abstract
          choose : {m : ℕ} → fst H ≃ Fin m → isFinSet (fst G)
            → isFinSet (fst B) → isFinSet (fst D) → T.∥ Fibre ∥₁ → Fibre
          choose {m} labels fg fb fd = minimum key sep finite
            where
            key : Fibre → ℕ
            key x = toℕ {m} (fst labels (fst test (fst x)))

            sep : (x y : Fibre) → key x ≡ key y → x ≡ y
            sep (x , p , q) (y , s , t) e = Σ≡Prop
              (λ _ → isProp× (GroupStr.is-set (snd B) _ _) (GroupStr.is-set (snd D) _ _))
              (mono (≡-× (p ∙ sym s) (≡-× (q ∙ sym t)
                (sym (retEq labels (fst test x))
                 ∙ cong (invEq labels) (toℕ-injective {m} e)
                 ∙ retEq labels (fst test y)))))

            finite : isFinSet Fibre
            finite = isFinSetΣ (_ , fg) λ x → _ , isFinSetΣ
              (_ , isFinSet≡ (_ , fb) (fst r x) a) λ _ → _ , isFinSet≡ (_ , fd) (fst d x) b

  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  import Cubical.Data.Sum.Base as Sum
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.MorphismProperties
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import ThreeByThree using (send)
  open import SplitKernel using (Klein; e₁; e₂)
  open import KleinByKlein using (two)
  open import ReflectingJamesReadout using (james; comparison)
  open import OddSphereFiniteness using (module Odd)
  open import DyadicPowers using (natural)
  open import NineteenExponent using (A; module P)
  open import NineteenMuLift using (RhoLift)
  open import NineteenThirdTransition using (G; q; z; small; result)
  open import NineteenThirdUpper using (Incoming; c)
  open import NineteenThirdChart using (Half; source; module M)
  open import ThirdEtaSquareSwap using (up)
  import NineteenMarked as Mark
  import NineteenThirdDetection as Test
  import NineteenThirdJames as J
  import NineteenThirdBinary as Binary
  import ThirdEtaAction as Eta
  import MooreJamesThird

  open IsGroupHom

  stable = compGroupHom up P.binary
  module D = Torsion G c 2 using (scale)

  module From (bound : small) (order : Incoming) (rho : RhoLift) where
    private
      t = result bound
      cover = snd (snd t)

    abstract
      mark : fst up z ≡ Test.target
      mark = T.rec (ST.squash₂ _ _) (λ { (u , e) →
        let h = cong (fst up) (Eta.At.square 19 u) ∙ e in
        T.rec (ST.squash₂ _ _) (Sum.rec
          (λ w → Empty.rec (Test.live (sym h ∙ cong (fst up) w ∙ pres1 (snd up))))
          (λ w → cong (fst up) (sym w) ∙ h)) (cover (fst (Eta.post 19) u)) }) (Test.hit rho)

      survives : ¬ isInKer stable z
      survives h = Mark.long (sym (natural P.binary 2 Mark.ξ)
        ∙ cong (fst P.binary) (sym mark) ∙ h)

      kernel : (x : fst G) → isInKer J.H x → isInKer D.scale x
        → isInKer stable x → x ≡ 1π' 22
      kernel x h d v = T.rec (ST.squash₂ _ _) (λ r →
        T.rec (ST.squash₂ _ _) (λ { (u , e) → T.rec (ST.squash₂ _ _)
          (Sum.rec (λ p → sym e ∙ p)
            (λ p → Empty.rec (survives (cong (fst stable) (sym p ∙ e) ∙ v)))) (cover u) })
          (J.At.With.project₂ r (fst t) order 1 x d
            (cong (fst tail) h ∙ pres1 (snd tail)))) comparison
        where
        tail : GroupHom M.Z Klein
        tail = compGroupHom J.project J.tail

    private
      module F = FiniteJointFibre.At J.H D.scale stable kernel using (module AtValues)

      labels : fst A ≃ Fin 16
      labels = compEquiv (invEquiv (fst Mark.chart)) (isoToEquiv (Iso-Fin×Fin-Fin· {8} {2}))

    abstract
      select : (i : fst Klein) → Half i
      select i = F.AtValues.choose (fst M.E² a) (fst M.q (fst M.E² a)) {m = 16} labels
        (Odd.finite 0 18) (Odd.finite 1 16) (Odd.finite 0 18)
        (T.rec T.squash₁ (λ r → MooreJamesThird.On.Degree.exists james r 19
          a (send {n = 2} source i (two i))) comparison)
        where
        a : fst M.G
        a = fst source i

    module Marked = Binary.From.With bound order rho (select e₂) (select e₁)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import EighteenLowerBounds using (five)
open import NineteenThirdTransition using (G)
open import ThirdEtaSquareSwap using (up)
open import NineteenThirdDetection using (target)
open import NineteenThirdIntegral public using (P; R)
import EighteenFiveSixMarked
import EighteenFourthKernel

import NineteenRhoLift
import NineteenThirdIntegral

module Selected = NineteenThirdChoice.From (EighteenFourthKernel.three five 2)
  EighteenFiveSixMarked.Both.five NineteenRhoLift.exists
private module M = Selected.Marked
open NineteenThirdIntegral.With M.chart public using
  (twenty-two-three; twenty-two-two; twenty-three-four; binary; three; eleven)

abstract
  short : fst (fst twenty-two-three) ((fone , fzero) , fzero , fzero) ≡ M.x
  short = binary _ ∙ M.first

  long : fst (fst twenty-two-three) ((fzero , fone) , fzero , fzero) ≡ M.y
  long = binary _ ∙ M.second

  stable-double : fst up (pos 2 ℤ[ G ]· M.y) ≡ target
  stable-double = cong (fst up) M.double ∙ Selected.mark
