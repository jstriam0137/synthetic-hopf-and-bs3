{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicHopfPeriod where

-- Compare lifts by their suspension and Hopf values. In an exact
-- column P,E, the single relation k H P(g) = 2h, for cyclic source
-- and Hopf target of the same order, kills their joint kernel by 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At {D X Y Z : Group₀} (n : ℕ) (d : GroupEquiv (ℤGroup/ suc n) D)
    (e : GroupEquiv (ℤGroup/ suc n) Z) (cx : Comm X) (cz : Comm Z)
    (P : GroupHom D X) (E : GroupHom X Y) (H : GroupHom X Z)
    (exact : (x : fst X) → isInKer E x → isInIm P x) where
  module A = Chart n D d
  module B = Chart n Z e
  private
    module V = GroupStr (snd X)
    module W = GroupStr (snd Y)
    module U = GroupStr (snd Z)
    r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) (GroupEquiv→GroupHom d)
    double = Torsion.scale X cx 2

    abstract
      translate : fst r B.generator ≡ A.generator
      translate = cong (fst (fst d)) (Cubical.Foundations.Equiv.retEq (fst e) _)

      transfer : (k : ℤ) → k ℤ[ Z ]· fst H (fst P A.generator) ≡ pos 2 ℤ[ Z ]· B.generator →
        (u : fst D) → isInKer H (fst P u) → Period 2 D u
      transfer k p u h = cong (pos 2 ℤ[ D ]·_) (sym (homPresℤ· r B.generator (pos j)
        ∙ cong (pos j ℤ[ D ]·_) translate ∙ A.generates u))
        ∙ sym (homPresℤ· r _ (pos 2))
        ∙ cong (fst r) (sym (homPresℤ· g B.generator (pos 2))
          ∙ cong (fst g) (sym p) ∙ homPresℤ· g _ k
          ∙ cong (k ℤ[ Z ]·_) (sym (homPresℤ· (compGroupHom P H) A.generator (pos j))
            ∙ cong (fst (compGroupHom P H)) (A.generates u) ∙ h)
          ∙ rUnitℤ· Z k) ∙ pres1 (snd r)
        where
        j : ℕ
        j = fst (invEq (fst d) u)
        g : GroupHom Z Z
        g = Torsion.scale Z cz j

  module Given (twice : T.∥ Σ[ k ∈ ℤ ] k ℤ[ Z ]· fst H (fst P A.generator) ≡ pos 2 ℤ[ Z ]· B.generator ∥₁) where
    abstract
      joint : (x : fst X) → isInKer E x → isInKer H x → Period 2 X x
      joint x p q = T.rec2 (V.is-set _ _) (λ { (k , t) (u , l) → cong (fst double) (sym l)
        ∙ send {n = 2} P u (transfer k t u (cong (fst H) l ∙ q)) }) twice (exact x p)

      same : (x y : fst X) → fst E x ≡ fst E y → fst H x ≡ fst H y →
        fst double x ≡ fst double y
      same x y p q = sym (V.·IdR _) ∙ cong (fst double x V.·_) (sym (V.·InvL _))
        ∙ V.·Assoc _ _ _ ∙ cong (V._· fst double y)
          (cong (fst double x V.·_) (sym (presinv (snd double) y)) ∙ sym (pres· (snd double) x _)
           ∙ joint (x V.· V.inv y)
             (pres· (snd E) x _ ∙ cong₂ W._·_ p (presinv (snd E) y) ∙ W.·InvR _)
             (pres· (snd H) x _ ∙ cong₂ U._·_ q (presinv (snd H) y) ∙ U.·InvR _)) ∙ V.·IdL _

      -- A representative of the midpoint which is an involution
      -- gives the full period on any lift of a generator.
      period : (m : ℕ) → 2 · m ≡ suc n → (x y : fst X) →
        fst H x ≡ B.generator → pos m ℤ[ Y ]· fst E x ≡ fst E y →
        fst H y ≡ pos m ℤ[ Z ]· B.generator → Period 2 X y → Period (suc n) X x
      period m eq x y h p q t = cong (λ j → pos j ℤ[ X ]· x) (sym eq)
        ∙ multiply X x 2 m ∙ same _ y (homPresℤ· E x (pos m) ∙ p)
          (homPresℤ· H x (pos m) ∙ cong (pos m ℤ[ Z ]·_) h ∙ sym q) ∙ t

-- Move the Hopf value within its coset without changing suspension.
module Correct {X Y Z : Group₀} (E : GroupHom X Y) (H : GroupHom X Z) (t : GroupHom Z Z)
    (even : (z : fst Z) → isInKer t z → T.∥ Σ[ v ∈ fst X ] isInKer E v × (fst H v ≡ z) ∥₁) where
  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    module C = GroupStr (snd Z)
  abstract
    change : (x : fst X) (z : fst Z) → fst t (fst H x) ≡ fst t z →
      T.∥ Σ[ y ∈ fst X ] (fst E y ≡ fst E x) × (fst H y ≡ z) ∥₁
    change x z p = T.map (λ { (v , k , q) → (v A.· x) ,
      (pres· (snd E) v x ∙ cong (B._· fst E x) k ∙ B.·IdL _) ,
      (pres· (snd H) v x ∙ cong (C._· fst H x) q ∙ sym (C.·Assoc _ _ _)
        ∙ cong (z C.·_) (C.·InvL _) ∙ C.·IdR _) })
      (even (z C.· C.inv (fst H x)) (pres· (snd t) z _ ∙ cong₂ C._·_ (sym p)
        (presinv (snd t) _) ∙ C.·InvR _))
