{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicLongReading where

-- A line of order eight mapping to an involution is read by
-- parity. The period-four test detects exactly the even inputs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open IsGroupHom

private
  parity : (k : ℕ) → Σ[ l ∈ ℕ ] ((k ≡ 2 · l) ⊎ (k ≡ suc (2 · l)))
  parity zero = zero , inl refl
  parity (suc k) with parity k
  ... | l , inl p = l , inr (cong suc p)
  ... | l , inr p = suc l , inl (cong suc p ∙ cong (λ j → suc (suc j)) (·-comm 2 l) ∙ ·-comm (suc l) 2)

module At {U R G : Group₀} (e : GroupEquiv U R)
    (line : GroupHom (ℤGroup/ 8) U)
    (cover : (x : fst U) → Period 8 U x → Σ[ i ∈ fst (ℤGroup/ 8) ] fst line i ≡ x)
    (period : (x : fst U) → Period 504 U x)
    (post : GroupHom R G)
    (two : Period 2 G (fst post (fst (fst e) (fst line fone)))) where
  module A = GroupStr (snd G)
  g = fst (fst e) (fst line fone)
  mark = fst post g

  private
    module C = Chart 7 (ℤGroup/ 8) idGroupEquiv
    f = compGroupHom line (GroupEquiv→GroupHom e)

    abstract
      value : (x : fst R) → Σ[ n ∈ ℕ ] pos n ℤ[ R ]· g ≡ pos 63 ℤ[ R ]· x
      value x =
        let u = invEq (fst e) x
            i , p = cover (pos 63 ℤ[ U ]· u) (sym (multiply U u 8 63) ∙ period u)
        in fst i , sym (homPresℤ· f fone (pos (fst i))) ∙ cong (fst f) (C.generates i)
          ∙ cong (fst (fst e)) p ∙ homPresℤ· (GroupEquiv→GroupHom e) u (pos 63)
          ∙ cong (pos 63 ℤ[ R ]·_) (secEq (fst e) x)

      small : (l : ℕ) → Period 4 R (pos (2 · l) ℤ[ R ]· g)
      small l = sym (multiply R g 4 (2 · l))
        ∙ cong (λ j → pos j ℤ[ R ]· g) (Cubical.Data.Nat.Properties.·-assoc 4 2 l ∙ ·-comm 8 l)
        ∙ multiply R g l 8 ∙ cong (pos l ℤ[ R ]·_) (send {n = 8} f fone (C.period fone))
        ∙ rUnitℤ· R (pos l)

      even : (l : ℕ) → Period (2 · l) G mark
      even l = cong (λ j → pos j ℤ[ G ]· mark) (·-comm 2 l)
        ∙ multiply G mark l 2 ∙ cong (pos l ℤ[ G ]·_) two ∙ rUnitℤ· G (pos l)

  abstract
    involutive : (x : fst R) → Period 2 G (pos 63 ℤ[ G ]· fst post x)
    involutive x =
      let n , p = value x
      in cong (pos 2 ℤ[ G ]·_) (sym (homPresℤ· post x (pos 63)) ∙ cong (fst post) (sym p)
        ∙ homPresℤ· post g (pos n)) ∙ sym (multiply G mark 2 n) ∙ even n

    read : (x : fst R) → ¬ Period 252 R x → pos 63 ℤ[ G ]· fst post x ≡ mark
    read x t with value x
    ... | n , p with parity n
    ... | l , inl a = Empty.rec (t (multiply R x 4 63
      ∙ cong (pos 4 ℤ[ R ]·_) (sym p ∙ cong (λ j → pos j ℤ[ R ]· g) a) ∙ small l))
    ... | l , inr a = sym (homPresℤ· post x (pos 63)) ∙ cong (fst post) (sym p)
      ∙ homPresℤ· post g (pos n) ∙ cong (λ j → pos j ℤ[ G ]· mark) a
      ∙ cong (mark A.·_) (even l) ∙ A.·IdR _
