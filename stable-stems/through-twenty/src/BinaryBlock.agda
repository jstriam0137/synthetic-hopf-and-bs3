{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryBlock where

-- Split off a cyclic summand detected by a homomorphism. The
-- remaining axes need only be independent in the kernel. A sharp
-- bound then proves surjectivity and controls all higher torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (ℕ; _·_; _^_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; fone; fzero; factorEquiv)
open import Cubical.Data.Sigma using (≃-×; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (combine)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period)
open import ThreeByThree using (send; Period)
open import BinaryBounds using (Upper)
open import DyadicScale using (doubles)
open import KernelLabels using (widen)
import BinaryInvolutions
import BinaryPairChart
import FiniteBinaryAxes
open IsGroupHom

module Split {G H K : Group₀} (c : Comm G) (f : GroupHom G H)
  (i : GroupHom K G) (mono : isInjective i) (vanish : (k : fst K) → isInKer f (fst i k))
  (y : fst G) (eight : Period 8 G y) (large : ¬ Period 4 H (fst f y)) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    module D = GroupStr (snd K)
    module L = Generated G y 7 eight
    module M = BinaryInvolutions.Line {H} (fst f y) (send {n = 8} f y eight) large

  map = combine c i L.hom
  abstract
    injective : isInjective map
    injective (k , j) p = ≡-× (mono k u) t
      where
      t : j ≡ fzero
      t = M.injective j (sym (homPresℤ· f y (pos (fst j))) ∙ sym (B.·IdL _)
        ∙ cong (B._· fst f (fst L.hom j)) (sym (vanish k)) ∙ sym (pres· (snd f) _ _)
        ∙ cong (fst f) p ∙ pres1 (snd f))
      u : isInKer i k
      u = sym (A.·IdR (fst i k)) ∙ cong (fst i k A.·_) (sym (pres1 (snd L.hom)) ∙ cong (fst L.hom) (sym t)) ∙ p

  module Full (r m : ℕ) (fits : 3 ≤ r) (list : Fin m ≃ fst K)
    (small : (k : fst K) → Period (2 ^ r) G (fst i k))
    (bound : Upper {G} (m · 8) c) where
    private module U = Torsion G c (2 ^ r)
    private
      abstract
        value : (x : fst (K ⊕ C 8)) → Period (2 ^ r) G (fst map x)
        value (k , j) = pres· (snd U.scale) _ _
          ∙ cong₂ A._·_ (small k) (widen G 3 r fits (fst L.hom j)
            (send {n = 8} L.hom j (period 7 1 j)))
          ∙ A.·IdL _
      incl : GroupHom (K ⊕ C 8) U.group
      fst incl x = fst map x , value x
      snd incl = makeIsGroupHom (λ x z → kerGroup≡ U.scale (pres· (snd map) x z))
      labels = compEquiv (invEquiv (factorEquiv {m} {8})) (≃-× list (idEquiv _))
      module F = FiniteBinaryAxes.Full (m · 8) labels (bound r) incl (λ x p → injective x (cong fst p))
      module P = BinaryPairChart.Full c r (m · 8) bound

    chart : GroupEquiv (K ⊕ C 8) U.group
    chart = F.chart
    abstract
      exponent : (j : ℕ) (x : fst G) → Period (2 ^ j) G x → Period (2 ^ r) G x
      exponent j x p = P.exponent (compEquiv labels (fst chart)) (x , T.∣ j , doubles G j x ∙ p ∣₁)

      first : (k : fst K) → fst (fst (fst chart) (k , fzero)) ≡ fst i k
      first k = A.·IdR _

      last : fst (fst (fst chart) (D.1g , fone)) ≡ y
      last = cong (A._· fst L.hom fone) (pres1 (snd i)) ∙ A.·IdL _ ∙ A.·IdR y
