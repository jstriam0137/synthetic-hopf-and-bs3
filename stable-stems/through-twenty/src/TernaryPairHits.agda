{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryPairHits where

-- A splitting gives both the saturated target condition and
-- nine distinct labels in the image from just two observed lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open import StemThree.FiniteFamilyBound
open IsGroupHom
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import PrimeTransfer using (Reduced)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import SaturatedKernel using (Hits)

private
  module Three = Test 2 (1 , tt) (1 , tt)
  abstract
    mono : {G : Group₀} (x : fst G) (p : Period 3 G x) →
      ¬ (x ≡ GroupStr.1g (snd G)) → isMono (Generated.hom G x 2 p)
    mono {G} x p h = Three.For.mono tt (Generated.hom G x 2 p) nz nz
      where
      nz : ¬ (pos 1 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
      nz e = h (sym (GroupStr.·IdR (snd G) x) ∙ e)

module At {A B C : Group₀} (a : Comm A) (b : Comm B) (e : GroupEquiv (DirProd A B) C) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)
    D = DirProd A B
    f = GroupEquiv→GroupHom e
    g = GroupEquiv→GroupHom (invGroupEquiv e)
  abstract
    reduced : Reduced 3 A → Reduced 3 B → Reduced 3 C
    reduced l r z p = sym (cong (pos 3 ℤ[ C ]·_) (secEq (fst e) z)) ∙ send {n = 3} f x
      (λ i → l (fst x) (cong fst t) i , r (snd x) (cong snd t) i)
      where
      x : fst D
      x = fst g z
      t : Period 3 D (pos 3 ℤ[ D ]· x)
      t = cong (pos 3 ℤ[ D ]·_) (sym (homPresℤ· g z (pos 3))) ∙ send {n = 3} g _ p

  module Mark {U : Group₀} (h : GroupHom U C)
    (x : fst A) (y : fst B) (tx : Period 3 A x) (ty : Period 3 B y)
    (lx : ¬ (x ≡ X.1g)) (ly : ¬ (y ≡ Y.1g))
    (ix : isInIm h (fst f (x , Y.1g))) (iy : isInIm h (fst f (X.1g , y))) where
    private
      module V = GroupStr (snd U)
      l : GroupHom A D
      l = (λ x → x , Y.1g) , makeIsGroupHom (λ x y k → x X.· y , Y.·IdR Y.1g (~ k))
      r : GroupHom B D
      r = (λ y → X.1g , y) , makeIsGroupHom (λ x y k → X.·IdR X.1g (~ k) , x Y.· y)
      code : Iso (Fin 3 × Fin 3) (Fin 9)
      code = Iso-Fin×Fin-Fin·
      key = Iso.inv code
      point : Fin 9 → fst D
      point i = (pos (fst (fst (key i))) ℤ[ A ]· x) , (pos (fst (snd (key i))) ℤ[ B ]· y)
      entry : Fin 9 → fst C
      entry i = fst f (point i)

      abstract
        distinct : {i j : Fin 9} → entry i ≡ entry j → i ≡ j
        distinct {i} {j} p = sym (Iso.sec code i) ∙ cong (Iso.fun code)
          (λ k → mono x tx lx {fst (key i)} {fst (key j)} (cong fst q) k , mono y ty ly {snd (key i)} {snd (key j)} (cong snd q) k) ∙ Iso.sec code j
          where
          q : point i ≡ point j
          q = sym (retEq (fst e) _) ∙ cong (fst g) p ∙ retEq (fst e) _

        small : (i : Fin 9) → Period 3 C (entry i)
        small i = send {n = 3} f _ (λ k →
          (homPresℤ· L.scale x m ∙ cong (m ℤ[ A ]·_) tx ∙ rUnitℤ· A m) k ,
          (homPresℤ· R.scale y n ∙ cong (n ℤ[ B ]·_) ty ∙ rUnitℤ· B n) k)
          where
          module L = Torsion A a 3
          module R = Torsion B b 3
          m n : Cubical.Data.Int.Base.ℤ
          m = pos (fst (fst (key i)))
          n = pos (fst (snd (key i)))

        image : (i : Fin 9) → isInIm h (entry i)
        image i = T.rec T.squash₁ (λ { (v , q) → T.map (λ { (w , rw) →
          (pos m ℤ[ U ]· v) V.· (pos n ℤ[ U ]· w) ,
          pres· (snd h) _ _ ∙ cong₂ Z._·_
            (homPresℤ· h v (pos m) ∙ cong (pos m ℤ[ C ]·_) q ∙ sym (homPresℤ· (compGroupHom l f) x (pos m)))
            (homPresℤ· h w (pos n) ∙ cong (pos n ℤ[ C ]·_) rw ∙ sym (homPresℤ· (compGroupHom r f) y (pos n)))
          ∙ sym (pres· (snd f) (fst l (pos m ℤ[ A ]· x)) (fst r (pos n ℤ[ B ]· y)))
          ∙ cong (fst f) (λ k → X.·IdR (pos m ℤ[ A ]· x) k , Y.·IdL (pos n ℤ[ B ]· y) k) }) iy }) ix
          where
          m n : ℕ
          m = fst (fst (key i))
          n = fst (snd (key i))

    hits : Hits 9 3 h
    hits = record { elem = entry ; distinct = distinct ; small = small ; image = image }
