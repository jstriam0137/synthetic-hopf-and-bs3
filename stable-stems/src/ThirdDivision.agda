{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdDivision where

-- A homomorphism from a cyclic group whose image contains an
-- order-three element has kernel contained in the triples.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; idIso)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Int using (ℤ; pos; negsuc; ·lCancel; abs)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as E
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using
  (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·-negsuc; gen₁-by; Iso-pres-gen₁; distrℤ·; ℤ·≡·)
open import ThirdTargets
import StemSeven.TorsionTransfer as TT

private
  module P = GroupStr (snd G)
  module Q = GroupStr (snd H)
  triple = TT.Torsion.scale G (π'-comm 3) 3
  open IsGroupHom

  iso : GroupIso (π'Gr 8 Z) G
  iso = compGroupIso (π'Gr≅πGr 8 Z) (compGroupIso step
    (compGroupIso (invGroupIso (π'Gr≅πGr 4 ((Ω^ 3) A))) (π'GrIso 4 (realize 3))))
    where
    step : GroupIso (πGr 8 Z) (πGr 4 ((Ω^ 3) A))
    step = idIso , makeIsGroupHom (λ x y → refl)

  t : fst G
  t = Iso.fun (fst iso) ST.∣ idfun∙ Z ∣₂

  abstract
    generates : gen₁-by G t
    generates = Iso-pres-gen₁ (π'Gr 8 Z) G ST.∣ idfun∙ Z ∣₂ (πₙ'Sⁿ-gen-by-idfun 8) iso

Divides : ℕ → fst G → Type₀
Divides n x = Σ[ y ∈ fst G ] pos n ℤ[ G ]· y ≡ x

abstract
  unique : (x : fst G) → isProp (Divides 9 x)
  unique x (y , p) (z , q) = let
    j = compGroupIso (invGroupIso iso) (πₙ'Sⁿ≅ℤ 8)
    read = GroupIso→GroupHom j
    eq = ·lCancel (pos 9) (fst read y) (fst read z)
      (ℤ·≡· (pos 9) (fst read y) ∙ sym (homPresℤ· read y (pos 9))
        ∙ cong (fst read) (p ∙ sym q) ∙ homPresℤ· read z (pos 9)
        ∙ sym (ℤ·≡· (pos 9) (fst read z))) (λ h → snotz (cong abs h))
    in Σ≡Prop (λ _ → P.is-set _ _) (sym (Iso.ret (fst j) y)
      ∙ cong (Iso.inv (fst j)) eq ∙ Iso.ret (fst j) z)

module On (p : GroupHom G H) (w : fst G)
  (period : pos 3 ℤ[ H ]· fst p w ≡ Q.1g) (nonzero : ¬ fst p w ≡ Q.1g) where
  private
    a = fst p w
    abstract
      hit : (n : ℕ) → isInKer p (pos n ℤ[ G ]· t) → pos n ℤ[ H ]· a ≡ Q.1g
      hit n z = let k , e = generates w
                    scale = TT.Torsion.scale H (π'-comm 3) n in
        cong (fst scale) (cong (fst p) e ∙ homPresℤ· p t k)
          ∙ homPresℤ· scale (fst p t) k
          ∙ cong (k ℤ[ H ]·_) (sym (homPresℤ· p t (pos n)) ∙ z) ∙ rUnitℤ· H k

      positive : (n : ℕ) → pos n ℤ[ H ]· a ≡ Q.1g → Divides 3 (pos n ℤ[ G ]· t)
      positive 0 e = P.1g , rUnitℤ· G (pos 3)
      positive 1 e = E.rec (nonzero (sym (Q.·IdR a) ∙ e))
      positive 2 e = E.rec (nonzero (sym (Q.·IdR a) ∙ cong (a Q.·_) (sym e) ∙ period))
      positive (suc (suc (suc n))) e = let
        y , q = positive n (sym (Q.·IdR (pos n ℤ[ H ]· a)) ∙ cong ((pos n ℤ[ H ]· a) Q.·_) (sym period)
          ∙ sym (distrℤ· H a (pos n) (pos 3)) ∙ e)
        in (y P.· t) , pres· (snd triple) y t ∙ cong (P._· fst triple t) q
          ∙ sym (distrℤ· G t (pos n) (pos 3))

      signed : (m : ℤ) → isInKer p (m ℤ[ G ]· t) → Divides 3 (m ℤ[ G ]· t)
      signed (pos n) z = positive n (hit n z)
      signed (negsuc n) z = let
        x = pos (suc n) ℤ[ G ]· t
        y , q = positive (suc n) (hit (suc n)
          (sym (GroupTheory.invInv H (fst p x)) ∙ cong Q.inv
            (sym (presinv (snd p) x) ∙ cong (fst p) (sym (ℤ·-negsuc G n t)) ∙ z)
            ∙ GroupTheory.inv1g H))
        in P.inv y , presinv (snd triple) y ∙ cong P.inv q ∙ sym (ℤ·-negsuc G n t)

  abstract
    divides : (x : fst G) → isInKer p x → Divides 3 x
    divides x e = let m , a = generates x
      in subst (Divides 3) (sym a) (signed m (cong (fst p) (sym a) ∙ e))
