{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdPrimitive where

-- A witness in a fibre detects a primitive multiple modulo three.
-- Its projection cannot be the projection of a three-torsion class.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·; rUnitℤ·ℤ; ℤ·≡·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open IsGroupHom

module Obstruction {H K X : Group₀} (δ : GroupHom H K) (p : GroupHom K X)
  (c : Comm K) (complex : (w : fst H) → isInKer p (fst δ w)) where
  private
    module A = GroupStr (snd K)
    module B = GroupStr (snd X)
    three = Torsion.scale K c 3

  abstract
    indivisible : (w : fst H) (v : fst K) → pos 3 ℤ[ K ]· v ≡ fst δ w →
      ((x : fst K) → pos 3 ℤ[ K ]· x ≡ A.1g → ¬ (fst p x ≡ fst p v)) →
      (u : fst H) → ¬ (w ≡ pos 3 ℤ[ H ]· u)
    indivisible w v r nz u e = nz (v A.· A.inv (fst δ u))
      (pres· (snd three) v (A.inv (fst δ u))
        ∙ cong₂ A._·_ (r ∙ cong (fst δ) e ∙ homPresℤ· δ u (pos 3))
          (presinv (snd three) (fst δ u)) ∙ A.·InvR _)
      (pres· (snd p) v (A.inv (fst δ u)) ∙ cong (fst p v B.·_)
        (presinv (snd p) _ ∙ cong B.inv (complex u) ∙ GroupTheory.inv1g X) ∙ B.·IdR _)

module Action {H G : Group₀} (c : Comm H) (f : GroupHom H G) (t : fst H)
  (period : pos 3 ℤ[ G ]· fst f t ≡ GroupStr.1g (snd G)) where
  private
    module B = GroupStr (snd G)
    module C = Generated G (fst f t) 2 period
    powers : GroupHom ℤGroup H
    powers = (_ℤ[ H ]· t) , makeIsGroupHom (distrℤ· H t)

    abstract
      multiple : (k : ℤ) → isInKer (modulo 2) k →
        Σ[ u ∈ fst H ] k ℤ[ H ]· t ≡ pos 3 ℤ[ H ]· u
      multiple k e = let l = modulo-zero-multiple 2 k e
        in (fst l ℤ[ H ]· t) , cong (fst powers) (sym (snd l) ∙ ℤ·≡· (fst l) (pos 3))
          ∙ homPresℤ· powers (pos 3) (fst l)
          ∙ sym (homPresℤ· (Torsion.scale H c 3) t (fst l))

      evaluate : (k : ℤ) → fst C.hom (fst (modulo 2) k) ≡ fst f (k ℤ[ H ]· t)
      evaluate k = cong (fst C.hom) (sym (cong (fst (modulo 2)) (rUnitℤ·ℤ k))
          ∙ homPresℤ· (modulo 2) (pos 1) k)
        ∙ homPresℤ· C.hom (1 , tt) k ∙ cong (k ℤ[ G ]·_) (B.·IdR _)
        ∙ sym (homPresℤ· f t k)

  abstract
    detect : (w : fst H) → ((u : fst H) → ¬ (w ≡ pos 3 ℤ[ H ]· u)) →
      isInKer f w → (k : ℤ) → w ≡ k ℤ[ H ]· t → isInKer f t
    detect w prim z k r = cases (fst (modulo 2) k) refl
      where
      value : (j : Fin 3) → j ≡ fst (modulo 2) k → fst C.hom j ≡ B.1g
      value j l = cong (fst C.hom) l ∙ evaluate k ∙ cong (fst f) (sym r) ∙ z
      cases : (j : Fin 3) → j ≡ fst (modulo 2) k → isInKer f t
      cases (0 , _) p = let m = multiple k (sym p ∙ toℕ-injective {k = 3} refl)
        in Empty.rec (prim (fst m) (r ∙ snd m))
      cases (1 , _) p = sym (B.·IdR _) ∙ value _ p
      cases (2 , _) p = sym (B.·IdR _) ∙ cong (fst f t B.·_) (sym (value _ p)) ∙ period
      cases (suc (suc (suc _)) , p) _ = Empty.rec p
