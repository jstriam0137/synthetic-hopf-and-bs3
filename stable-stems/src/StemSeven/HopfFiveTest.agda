{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HopfFiveTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (GroupStr)
import StemSeven.HopfLoopPower as HP
import StemSeven.TorsionTransfer as TT

private
  module HopfAdditive where
    -- Additivity alone suffices for an operation of the indicated degree.
    -- Binary delooping produces the needed nullity on the loop space.
    open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPlus)
    open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (0ₖ)
    open import Cubical.ZCohomology.Properties using (Iso-Kn-ΩKn+1; Kn→ΩKn+1)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import StemSeven.Projection using (Projection)
    open import StemSeven.LoopCoefficient using (null-loop)
    open import StemSeven.BinaryDeloopK using (Additive)
    open import StemSeven.HopfLoopPower using (Y; u; Coefficients; module Action)
    import StemSeven.BinaryDeloopK as D

    private
      module LiftOp (T : Pointed₀) (c : isConnected 11 (typ T))
        (f : coHomK-ptd 8 →∙ Ω T) (b : coHomK-ptd 9 →∙ T)
        (eq : (x : coHomK 8) → fst (Ω→ b) (Kn→ΩKn+1 8 x) ≡ fst f x) where
        r = fst b
        g : S₊ 9 → typ T
        g x = r Tr.∣ x ∣ₕ
        abstract
          null : PT.∥ ((x : S₊ 9) → g x ≡ pt T) ∥₁
          null = Dim.sphere 9 (λ x → g x ≡ pt T) (λ x → isConnectedPath 10 c _ _)

          vanishes : ((x : S₊ 9) → g x ≡ pt T) → (p : Y) → fst f (u p) ≡ refl
          vanishes e p = sym (eq (u p)) ∙ cong
            (λ q → sym (snd b) ∙∙ q ∙∙ snd b)
            (cong (cong r) (Iso.sec (Iso-Kn-ΩKn+1 8) (cong Tr.∣_∣ₕ p))
              ∙ null-loop g (pt T) e _ p) ∙ ∙∙lCancel (snd b)

          result : PT.∥ ((p : Y) → fst f (u p) ≡ refl) ∥₁
          result = PT.map vanishes null

    module Along (T : Pointed₀) (c : isConnected 11 (typ T)) (l : isOfHLevel 19 (typ T))
      (f : coHomK-ptd 8 →∙ Ω T) (a : Additive 8 T f) where
      private
        module B = D.On 8 T (isOfHLevelPlus 8 l) f a
        abstract
          result : PT.∥ ((p : Y) → fst f (u p) ≡ refl) ∥₁
          result = LiftOp.result T c f B.operation B.loops

      module On (h : Projection) where
        open HP.On h using (C; α; module Test; module With)
        A = Coefficients T C
        value = fst (Action.operation 8 T (fst f) a C) α
        private
          module U = GroupStr (snd A)
        abstract
          kills : (n : ℕ) → Test.Null n → pos n ℤ[ A ]· value ≡ U.1g
          kills n z = PT.rec (U.is-set _ _) (λ e → With.kills T (fst f) a e n z) result

          detects : (p n : ℕ) → TT.Inverse p n → pos p ℤ[ A ]· value ≡ U.1g →
            ¬ value ≡ U.1g → ¬ Test.Null n
          detects p n (i , inv) per nz z = nz (sym (inv A value per)
            ∙ cong (pos i ℤ[ A ]·_) (kills n z) ∙ rUnitℤ· A (pos i))

-- A test on the unsuspended cone for the five-primary component of
-- the given projection. No global Cartan formula, additivity or
-- delooping is part of the input. The actual inequality on this
-- particular cone is a separate geometric calculation.
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₕ_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Projection using (G; Projection)
open import StemSeven.Stable using (K; stabilize; bridge; comparison-path)
open import StemSeven.FiveReduction using (T; connected; truncated)
open import StemSeven.OddFiveOperation public using (Operation; Target)
open import StemSeven.FiveExponent using (conn)
import StemSeven.OddFiveOperation as Q
import StemSeven.FiveExponent as Exp
import StemSeven.HopfFifthSquare as H5

module On (h : Projection) where
  open HP.On h public using (C; α; module Test)
  open Q.On C public using (B; apply)
  Difference : Operation → Type₀
  Difference q = ¬ apply q α ≡ apply q (-ₕ α)
  Witness = PT.∥ Σ[ q ∈ Operation ] Difference q ∥₁

  private
    module Based (q : Operation) (b : q (0ₖ 8) ≡ refl) where
      module O = Q.On.Based C (q , b)
      module A = HopfAdditive.Along.On T (isConnectedSubtr 11 7 connected)
        truncated O.odd O.additive h
      abstract
        detects : (n : ℕ) → TT.Inverse 5 n → Difference q → ¬ Test.Null n
        detects n inv nz = A.detects 5 n inv (Exp.For.exponent C (H5.On.dimension h) A.value)
          (λ z → nz (O.detect α z))

    abstract
      reflect : (n : ℕ) → pos n ℤ[ K ]· stabilize h ≡ GroupStr.1g (snd K) → Test.Null n
      reflect n p = sym (retEq (fst bridge) _) ∙ cong (invEq (fst bridge))
        (homPresℤ· (GroupEquiv→GroupHom bridge) _ (pos n)
          ∙ cong (pos n ℤ[ K ]·_) (comparison-path h) ∙ p ∙ sym (IsGroupHom.pres1 (snd bridge)))
        ∙ retEq (fst bridge) _

  abstract
    detects : (n : ℕ) → TT.Inverse 5 n → Witness → ¬ Test.Null n
    detects n inv = PT.rec (isProp¬ _) λ { (q , nz) →
      Tr.rec (isProp¬ _) (λ b → Based.detects q b n inv nz)
        (fst (isConnectedSubtr 1 15 (isConnectedPath 16 conn (q (0ₖ 8)) refl))) }

    stable : (n : ℕ) → TT.Inverse 5 n → Witness →
      ¬ pos n ℤ[ K ]· stabilize h ≡ GroupStr.1g (snd K)
    stable n inv w p = detects n inv w (reflect n p)

    at-five : Witness → ¬ Test.Null 48
    at-five = detects 48 (TT.inverse 5 48 2 19 refl)

    stable-at-five : Witness → ¬ pos 48 ℤ[ K ]· stabilize h ≡ GroupStr.1g (snd K)
    stable-at-five = stable 48 (TT.inverse 5 48 2 19 refl)
