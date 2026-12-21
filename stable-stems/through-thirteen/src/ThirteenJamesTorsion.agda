{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenJamesTorsion where

-- The exceptional cyclic direction in the relative James group
-- has odd exponent at most three. Doubling a wedge class puts it
-- on the cross cell, and the second arm projects to π₁₀(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'Iso)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
import TwelfthBottom
import TwelfthFourthTest
import RimColumns
import JamesPair
import CrossAttachment as C

open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (quaternionic; third-stem; nine-three)
import FibreCrossExponent
open IsGroupHom
open import RimDirection using (F; J₂; i; δ; Spans)
private
  module Pair = JamesPair.At M.rim M.rim-connected
  G₄ = π'Gr 9 (S₊∙ 4)
  H = π'Gr 9 (S₊∙ 7)
  K = π'Gr 8 (S₊∙ 3)
  s = quaternionic 8
  g = GroupEquiv→GroupHom s

  abstract
    twenty-four : (x : fst G₄) → pos 24 ℤ[ G₄ ]· x ≡ 1π' 10
    twenty-four x = let t = invEq (fst s) x in
      cong (pos 24 ℤ[ G₄ ]·_) (sym (secEq (fst s) x))
      ∙ sym (homPresℤ· g t (pos 24))
      ∙ cong (fst g) (≡-× (Chart.period 23 H (third-stem 2) (fst t))
          (multiply K (snd t) 8 3 ∙ cong (pos 8 ℤ[ K ]·_) (Chart.period 2 K nine-three (snd t))
            ∙ rUnitℤ· K (pos 8))) ∙ pres1 (snd g)

    conn : isConnected 3 (typ M.Q.fib)
    conn = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 2
      (isConnectedFunSubtr 2 8 _ M.rim-connected) (isConnected→isConnectedFun 3 (isConnectedSubtr 3 5 (sphereConnected 7))))

  module Period = FibreCrossExponent.At M.bottom conn 24 twenty-four

  open RimDirection.Relative using (sphere)
  scale₈ = Torsion.scale F (π'-comm 14 {A = M.Q.fib}) 8
  scale₂₄ = Torsion.scale F (π'-comm 14 {A = M.Q.fib}) 24

  module At (h : JamesPair.W →∙ M.Q.fib)
      (covers : (x : fst F) → isInIm (π'∘∙Hom 15 h) (pos 16 ℤ[ F ]· x)) where
    open RimDirection.Relative.At h covers public using (line; y; hit; spans)
    abstract
      cross-period : pos 24 ℤ[ F ]· y ≡ 1π' 16
      cross-period = Period.Map.kills h
        (h ∘∙ (C.attach ∘∙ Iso.fun (pre∘∙equiv sphere) (idfun∙ (S₊∙ 16)))) refl

      on-lift : (c : fst J₂) → fst δ c ≡ pos 8 ℤ[ F ]· y → isInIm i (pos 24 ℤ[ J₂ ]· c)
      on-lift c p = M.Q.Ker-B→fib⊂Im-A→B 15 _
        (homPresℤ· δ c (pos 24) ∙ cong (pos 24 ℤ[ F ]·_) p
          ∙ sym (homPresℤ· scale₈ y (pos 24)) ∙ cong (fst scale₈) cross-period ∙ pres1 (snd scale₈))

      killed : (v : fst F) → pos 24 ℤ[ F ]· (pos 2 ℤ[ F ]· (pos 16 ℤ[ F ]· v)) ≡ 1π' 16
      killed v = T.rec (S.squash₂ _ _) (λ { (k , t) → cong (fst scale₂₄) (sym t)
        ∙ homPresℤ· scale₂₄ y k ∙ cong (k ℤ[ F ]·_) cross-period ∙ rUnitℤ· F k }) (line v)

abstract
  period : (v : fst F) → pos 24 ℤ[ F ]· (pos 2 ℤ[ F ]· (pos 16 ℤ[ F ]· v)) ≡ 1π' 16
  period v = T.rec (S.squash₂ _ _) (λ { (u , sur) → T.rec (S.squash₂ _ _) (λ { (h , cover) →
    At.killed h cover v }) (Pair.cover 16 RimColumns.mono u sur TwelfthBottom.cofiber) }) RimColumns.generator

  descend : (x : fst J₂) → isInIm i (pos 24 ℤ[ J₂ ]· (pos 2 ℤ[ J₂ ]· (pos 16 ℤ[ J₂ ]· x)))
  descend x = M.Q.Ker-B→fib⊂Im-A→B 15 _
    (homPresℤ· δ (pos 2 ℤ[ J₂ ]· (pos 16 ℤ[ J₂ ]· x)) (pos 24)
      ∙ cong (pos 24 ℤ[ F ]·_) (homPresℤ· δ (pos 16 ℤ[ J₂ ]· x) (pos 2)
        ∙ cong (pos 2 ℤ[ F ]·_) (homPresℤ· δ x (pos 16))) ∙ period _)

  bounded : T.∥ Σ[ c ∈ fst J₂ ] Spans c × isInIm i (pos 24 ℤ[ J₂ ]· c) ∥₁
  bounded = T.rec T.squash₁ (λ { (u , sur) → T.rec T.squash₁ (λ { (h , cover) →
    T.map (λ { (c , p) → c , At.spans h cover c p , At.on-lift h cover c p })
      (At.hit h cover) }) (Pair.cover 16 RimColumns.mono u sur TwelfthBottom.cofiber) }) RimColumns.generator

-- Read the relative calculation back on the sphere and on every
-- quotient of π₁₈(S⁵). The bound on a chosen cyclic generator
-- uses the period of the actual attaching map before the two
-- factors 16 and 2 incurred when spanning the relative group.
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import ThirteenCyclicDescent using (module Transfer; Cyclic)
open import AlphaBetaDescent using (double)
open import AlphaBetaRise using (module Four)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (G)

Bounded : {B : Group₀} → GroupHom Four.D₃ B → Type₀
Bounded {B} E = T.∥ Σ[ c ∈ fst B ] Cyclic E c × isInIm E (pos 8 ℤ[ B ]· (pos 24 ℤ[ B ]· c)) ∥₁

Bound : {B : Group₀} → GroupHom Four.D₃ B → Type₀
Bound {B} E = (x : fst B) → isInIm E
  (pos 8 ℤ[ B ]· (pos 24 ℤ[ B ]· (pos 2 ℤ[ B ]· (pos 16 ℤ[ B ]· (pos 4 ℤ[ B ]· x)))))

module Quotient {B : Group₀} (f : GroupHom G B) (onto : isSurjective f) where
  private
    open Transfer.Along f onto
    abstract
      push : (c : fst J₂) → isInIm i (pos 24 ℤ[ J₂ ]· c) →
        isInIm E (pos 8 ℤ[ B ]· (pos 24 ℤ[ B ]· fst r c))
      push c = T.rec T.squash₁ λ { (u , t) → subst (λ y → isInIm E (pos 8 ℤ[ B ]· y))
        (cong (fst r) t ∙ homPresℤ· r c (pos 24)) (low u) }

  abstract
    cyclic : Bounded E
    cyclic = T.map (λ { (c , span , p) → fst r c , spans c span , push c p }) bounded

    bound : Bound E
    bound x = T.rec T.squash₁ (λ { (u , t) →
      subst (λ y → isInIm E (pos 8 ℤ[ B ]· (pos 24 ℤ[ B ]· y)))
        (homPresℤ· r (pos 16 ℤ[ J₂ ]· u) (pos 2)
          ∙ cong (pos 2 ℤ[ B ]·_) (homPresℤ· r u (pos 16) ∙ cong (pos 16 ℤ[ B ]·_) t))
        (push (pos 2 ℤ[ J₂ ]· (pos 16 ℤ[ J₂ ]· u)) (descend u)) }) (lifted x)

abstract
  double-cyclic : Bounded double
  double-cyclic = Quotient.cyclic idGroupHom (λ x → T.∣ x , refl ∣₁)

  double-bound : Bound double
  double-bound = Quotient.bound idGroupHom (λ x → T.∣ x , refl ∣₁)
