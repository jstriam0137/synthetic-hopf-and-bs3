{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OrderedInvolutions where

-- A list of the dyadic classes suffices to choose the C₈ axis and
-- a pair of complementary involutions. The numerical estimates and
-- the existence of an element of order eight remain propositions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin; any?)
open import Cubical.Data.Fin.Properties using (pigeonhole)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_; Discrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import ThreeByThree using (send; Period)
open import DyadicScale using (doubles)
open import BinaryInvolutions using (Large; module Along)
open import BinarySaturation using (Size; Part)
open import InvolutiveBasis using (Model; module At)
open import FiniteKernelLift using (Family)
open import FiniteQuotientFamily using (module Search)
import BinarySaturation as Sat

abstract
  choose : {m : ℕ} (P : Fin m → Type₀) → ((i : Fin m) → Dec (P i)) →
    T.∥ Σ[ i ∈ Fin m ] P i ∥₁ → Σ[ i ∈ Fin m ] P i
  choose {m} P d t with any? {n = m} {P = P} d
  ... | yes z = z
  ... | no f = Empty.rec (T.rec Empty.isProp⊥ f t)

module Enumerate {G : Group₀} (c : Comm G) (s : Size 32 G)
  (f : Family 32 (fst (Torsion.group G c 8))) where
  module A = Along {G} c
  module B = Torsion G c 8
  private
    value = fst f
    labels : Fin 32 → Part G
    labels i = fst (value i) , T.∣ 3 , doubles G 3 _ ∙ snd (value i) ∣₁

  abstract
    table : Fin 32 ≃ Part G
    table = labels , finite-equivalence
      (isSetΣ (GroupStr.is-set (snd G)) (λ _ → isProp→isSet T.squash₁))
      (Sat.At.bound {G} c 32 (A.upper 32 s)) labels
      (λ p → snd f (kerGroup≡ B.scale (cong fst p)))

module With {G : Group₀} (c : Comm G) (table : Fin 32 ≃ Part G) (exp : Along.Exponent {G} c) where
  module A = Along {G} c
  module B = Torsion G c 8
  private module W = Torsion G c 2
  private
    module V = GroupStr (snd B.group)
    value : Fin 32 → fst B.group
    value i = fst (fst table i) , exp (fst table i)
    module D = A.AtSize 32 table

    abstract
      dec : Discrete (fst B.group)
      dec = D.dec 3

      test : (n : ℕ) (x : fst B.group) → Dec (Period n G (fst x))
      test n x with dec (fst (Torsion.scale G c n) (fst x) ,
        send {n = 8} (Torsion.scale G c n) (fst x) (snd x)) V.1g
      ... | yes p = yes (cong fst p)
      ... | no t = no (λ q → t (kerGroup≡ B.scale q))

    retract : Fin 32 → fst W.group
    retract i with test 2 (value i)
    ... | yes p = fst (value i) , p
    ... | no _ = GroupStr.1g (snd W.group)

    fixed : (i : Fin 32) (z : fst W.group) → fst (value i) ≡ fst z → retract i ≡ z
    fixed i z p with test 2 (value i)
    ... | yes _ = kerGroup≡ W.scale p
    ... | no t = Empty.rec (t (subst (Period 2 G) (sym p) (snd z)))

    onto : (z : fst W.group) → T.∥ Σ[ i ∈ Fin 32 ] retract i ≡ z ∥₁
    onto z = let v : Part G
                 v = fst z , T.∣ 1 , doubles G 1 _ ∙ snd z ∣₁
             in T.∣ invEq table v , fixed (invEq table v) z (cong fst (secEq table v)) ∣₁

    module Find = Search 32 retract onto (λ i j → D.dec 1 (retract i) (retract j))

    abstract
      short : A.Involutions 8 → Family 8 (fst W.group)
      short t = Find.family 7 λ b → T.rec Empty.isProp⊥ (λ a →
        T.rec Empty.isProp⊥ (λ { (v , p) →
          let i , j , ne , u = pigeonhole {m = 7} {n = 8} (0 , refl) v
          in ne (snd a (p i j u)) }) (b 8 (fst a))) t

    Live : Fin 32 → Type₀
    Live i = ¬ Period 4 G (fst (value i))

    live? : (i : Fin 32) → Dec (Live i)
    live? i with test 4 (value i)
    ... | yes t = no (λ f → f t)
    ... | no a = yes a

    long : Large G → Σ[ i ∈ Fin 32 ] Live i
    long s = choose Live live? (T.map (λ { (x , q) →
      invEq table x , λ p → q (subst (Period 4 G) (cong fst (secEq table x)) p) }) s)

  abstract
    chart : A.Involutions 8 → Large G → GroupEquiv Model B.group
    chart t u = At.Given.chart {G} c table (short t) (value (fst (long u))) (snd (long u))
