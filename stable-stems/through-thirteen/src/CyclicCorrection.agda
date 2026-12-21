{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicCorrection where

-- For a pair of consecutive exact sequences, replace a class by a
-- desuspending one with the same image in a later group. It suffices
-- to correct a single generator of the kernel of the next column.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- A map C_m → C_d taking generator to generator has kernel generated
-- by d times the first generator, independently of any chosen m/d.
module Column {G B : Group₀} (m d : ℕ) (g : GroupEquiv (ℤGroup/ suc m) G)
    (b : GroupEquiv (ℤGroup/ suc d) B) (p : GroupHom G B)
    (mark : fst p (Chart.generator m G g) ≡ Chart.generator d B b) where
  private
    module A = Chart m G g
    module C = Chart d B b
    u = A.generator
    D = suc d

  abstract
    generates : (x : fst G) → isInKer p x →
      Σ[ q ∈ ℕ ] pos q ℤ[ G ]· (pos D ℤ[ G ]· u) ≡ x
    generates x t = q , sym (multiply G u q D) ∙ cong (λ j → pos j ℤ[ G ]· u)
      (·-comm q D ∙ sym (cong (_+ (D · q)) r) ∙ ≡remainder+quotient D n) ∙ A.generates x
      where
      n : ℕ
      n = fst (invEq (fst g) x)
      q : ℕ
      q = quotient n / D
      r : n mod D ≡ 0
      r = C.detect n (cong (pos n ℤ[ B ]·_) (sym mark) ∙ sym (homPresℤ· p u (pos n))
        ∙ cong (fst p) (A.generates x) ∙ t)

module Along {V A Z Y : Group₀} (i : GroupHom V A) (h : GroupHom A Z) (f : GroupHom A Y)
    (exact : (x : fst A) → isInKer h x → isInIm i x)
    (c : fst A) (dies : isInKer f c)
    (cover : (x : fst A) → Σ[ k ∈ ℕ ] pos k ℤ[ Z ]· fst h c ≡ fst h x) where
  private
    module U = GroupStr (snd A)
    module W = GroupStr (snd Z)
    module B = GroupStr (snd Y)

  abstract
    descend : (x : fst A) → isInIm (compGroupHom i f) (fst f x)
    descend x = T.map (λ { (v , t) → v , cong (fst f) t ∙ pres· (snd f) x _
      ∙ cong (fst f x B.·_) (presinv (snd f) y ∙ cong B.inv
        (homPresℤ· f c (pos n) ∙ cong (pos n ℤ[ Y ]·_) dies ∙ rUnitℤ· Y (pos n)))
      ∙ cong (fst f x B.·_) (GroupTheory.inv1g Y) ∙ B.·IdR _ })
      (exact (x U.· U.inv y) (pres· (snd h) x _ ∙ cong (fst h x W.·_) (presinv (snd h) y
        ∙ cong W.inv (homPresℤ· h c (pos n) ∙ snd (cover x))) ∙ W.·InvR _))
      where
      n : ℕ
      n = fst (cover x)
      y : fst A
      y = pos n ℤ[ A ]· c
