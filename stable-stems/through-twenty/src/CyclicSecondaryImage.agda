{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicSecondaryImage where

-- A cyclic right axis and two coprime corrections suffice to
-- classify the primary part of a secondary image. If δy=b(mζ)
-- for a generator ζ, the lower-stage correction for b(pmζ)
-- bounds the order of the class represented by y.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (powers)
open import ChosenCharts using (C)
open IsGroupHom

module At {K G V H : Group₀} (c : Comm H) (δ : GroupHom K G) (r : GroupHom K H)
  (d : ℕ) (zero : (y : fst K) → isInKer δ y → Period d H (fst r y)) where
  private
    module A = GroupStr (snd K)
    module B = GroupStr (snd G)
    module D = GroupStr (snd H)
    s = Torsion.scale H c d
  scale = compGroupHom r s

  abstract
    compare : (y z : fst K) → fst δ y ≡ fst δ z → fst scale y ≡ fst scale z
    compare y z p = GroupTheory.·CancelR H (D.inv (fst scale z))
      (cong (fst scale y D.·_) (sym (presinv (snd scale) z))
        ∙ sym (pres· (snd scale) y _)
        ∙ zero (y A.· A.inv z) (pres· (snd δ) _ _
          ∙ cong₂ B._·_ p (presinv (snd δ) z) ∙ B.·InvR _)
        ∙ sym (D.·InvR _))

  module Via (b : GroupHom V G) (m : ℕ) (z : fst V)
    (y : fst K) (e : fst δ y ≡ fst b (pos m ℤ[ V ]· z)) where
    x = fst scale y

    abstract
      period : (p : ℕ) → T.∥ Σ[ t ∈ fst K ] (fst δ t ≡ pos (p · m) ℤ[ G ]· fst b z)
        × Period d H (fst r t) ∥₁ → Period p H x
      period p adjusted = T.rec (D.is-set _ _) (λ { (t , q , a) →
        sym (homPresℤ· scale y (pos p)) ∙ compare _ t (homPresℤ· δ y (pos p)
          ∙ cong (pos p ℤ[ G ]·_) (e ∙ homPresℤ· b z (pos m))
          ∙ sym (multiply G (fst b z) p m) ∙ sym q) ∙ a }) adjusted

      span : (l : ℕ) (chart : GroupEquiv (C (suc l)) V) → z ≡ Chart.generator l V chart →
        (n : ℕ) → Inverse n (d · m) → (u : fst H) → Period n H u →
        T.∥ Σ[ w ∈ fst K ] (fst r w ≡ u) × isInIm b (fst δ w) ∥₁ →
        T.∥ Σ[ k ∈ ℕ ] pos k ℤ[ H ]· x ≡ u ∥₁
      span l chart gen n unit u t = T.rec T.squash₁ λ { (w , q , hit) → T.map
        (λ { (v , a) → realize w q v a }) hit }
        where
        realize : (w : fst K) → fst r w ≡ u → (v : fst V) → fst b v ≡ fst δ w →
          Σ[ k ∈ ℕ ] pos k ℤ[ H ]· x ≡ u
        realize w q v a = fst unit · k , multiply H x (fst unit) k
          ∙ cong (pos (fst unit) ℤ[ H ]·_) (sym (homPresℤ· scale y (pos k))
            ∙ compare _ _ (homPresℤ· δ y (pos k)
              ∙ cong (pos k ℤ[ G ]·_) (e ∙ homPresℤ· b z (pos m))
              ∙ powers G (fst b z) k m
              ∙ cong (pos m ℤ[ G ]·_) (sym (homPresℤ· b z (pos k))
                ∙ cong (fst b) (cong (pos k ℤ[ V ]·_) gen ∙ Chart.generates l V chart v) ∙ a)
              ∙ sym (homPresℤ· δ w (pos m)))
            ∙ cong (pos d ℤ[ H ]·_) (homPresℤ· r w (pos m) ∙ cong (pos m ℤ[ H ]·_) q)
            ∙ sym (multiply H u d m)) ∙ snd unit H u t
          where
          k : ℕ
          k = fst (invEq (fst chart) v)
