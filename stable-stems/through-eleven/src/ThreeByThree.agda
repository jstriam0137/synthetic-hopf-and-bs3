{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeByThree where

-- A three-class in a kernel and a lift of a three-class in the
-- quotient give nine distinct elements, whether or not the extension
-- splits. In particular, the first coordinate is only a set section.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open IsGroupHom

Index = Fin 3 × Fin 3
Period : (n : ℕ) (G : Group₀) → fst G → Type₀
Period n G x = pos n ℤ[ G ]· x ≡ GroupStr.1g (snd G)

record Nine (n : ℕ) (G : Group₀) : Type₀ where
  field
    entry : Index → fst G
    period : (i : Index) → Period n G (entry i)
    distinct : {i j : Index} → entry i ≡ entry j → i ≡ j

private
  module Three = Test 2 (1 , tt) (1 , tt)

  abstract
    mono : {G : Group₀} (x : fst G) (p : Period 3 G x) →
      ¬ (x ≡ GroupStr.1g (snd G)) → isMono (Generated.hom G x 2 p)
    mono {G} x p h = Three.For.mono tt (Generated.hom G x 2 p) nz nz
      where
      nz : ¬ (pos 1 ℤ[ G ]· x ≡ GroupStr.1g (snd G))
      nz e = h (sym (GroupStr.·IdR (snd G) x) ∙ e)

module Detect {G D : Group₀} (c : Comm G) (H : GroupHom G D)
  (x y : fst G) (n : ℕ) (px : Period (n · 3) G x)
  (ph : Period 3 D (fst H x)) (hx : ¬ (isInKer H x))
  (py : Period 3 G y) (hy : ¬ (y ≡ GroupStr.1g (snd G))) (ky : isInKer H y) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd D)
    s = Torsion.scale G c (n · 3)
    v : Fin 3 → fst G
    v i = pos (fst i) ℤ[ G ]· x
    w = Generated.map G y 2 py
    pair : Index → fst G
    pair (i , j) = v i A.· w j

  abstract
    read : (i j : Fin 3) → fst H (pair (i , j)) ≡ Generated.map D (fst H x) 2 ph i
    read i j = pres· (snd H) _ _ ∙ cong₂ B._·_ (homPresℤ· H x (pos (fst i)))
      (homPresℤ· H y (pos (fst j)) ∙ cong (pos (fst j) ℤ[ D ]·_) ky
        ∙ rUnitℤ· D (pos (fst j))) ∙ B.·IdR _

    distinct : {a b : Index} → pair a ≡ pair b → a ≡ b
    distinct {i , j} {k , l} e = cong₂ _,_ u (mono y py hy (GroupTheory.·CancelL G (v k)
      (cong (λ z → v z A.· w j) (sym u) ∙ e)))
      where
      u : i ≡ k
      u = mono (fst H x) ph hx (sym (read i j) ∙ cong (fst H) e ∙ read k l)

    period : (i : Index) → Period (n · 3) G (pair i)
    period (i , j) = pres· (snd s) _ _ ∙ cong₂ A._·_
      (homPresℤ· s x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ G ]·_) px ∙ rUnitℤ· G _)
      (homPresℤ· s y (pos (fst j)) ∙ cong (pos (fst j) ℤ[ G ]·_)
        (multiply G y n 3 ∙ cong (pos n ℤ[ G ]·_) py ∙ rUnitℤ· G _) ∙ rUnitℤ· G _)
      ∙ A.·IdR _

  nine : Nine (n · 3) G
  nine = record { entry = pair ; period = period ; distinct = distinct }

Reflects : {A B : Group₀} (n : ℕ) → GroupHom A B → Type₀
Reflects {A} n f = (x : fst A) → Period n A x → isInKer f x → x ≡ GroupStr.1g (snd A)

module _ {A B : Group₀} {n : ℕ} (f : GroupHom A B) where
  abstract
    send : (x : fst A) → Period n A x → Period n B (fst f x)
    send x p = sym (homPresℤ· f x (pos n)) ∙ cong (fst f) p ∙ pres1 (snd f)

  module Transfer (c : Comm A) (r : Reflects n f) (z : Nine n A) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
      open Nine z
      s = Torsion.scale A c n

    abstract
      separate : {i j : Index} → fst f (entry i) ≡ fst f (entry j) → i ≡ j
      separate {i} {j} e = distinct (GroupTheory.·CancelR A (X.inv (entry j))
        (r (entry i X.· X.inv (entry j))
          (pres· (snd s) _ _ ∙ cong₂ X._·_ (period i)
            (presinv (snd s) _ ∙ cong X.inv (period j)) ∙ X.·InvR _)
          (pres· (snd f) _ _ ∙ cong₂ Y._·_ e (presinv (snd f) _) ∙ Y.·InvR _)
          ∙ sym (X.·InvR _)))

    along : Nine n B
    Nine.entry along i = fst f (entry i)
    Nine.period along i = send _ (period i)
    Nine.distinct along = separate
