{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.StableSplit where

-- A multiple of every class lifts through the suspension map. Its
-- source exponent bounds the target. Use the resulting Bézout
-- identities to separate the three primary components.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CoprimeSplit using (product)
import StemSeven.CoprimeSplit as CRT
import StemSeven.TorsionTransfer as TT
import StemSeven.TorsionBridge as B

private
  open IsGroupHom

  binary : (r : ℕ) → TT.Inverse (suc (2 · r)) 16384
  binary r = TT.compose {m = 16} {n = 1024} (TT.sixteen r)
    (TT.compose {m = 16} {n = 64} (TT.sixteen r)
      (TT.compose {m = 8} {n = 8} (TT.eight r) (TT.eight r)))

  first : TT.Inverse 5 442368
  first = TT.inverse 5 442368 2 176947 refl

  second : TT.Inverse 27 16384
  second = TT.inverse 27 16384 16 9709 refl

Period : Group₀ → ℕ → Type₀
Period A n = (x : fst A) → pos n ℤ[ A ]· x ≡ GroupStr.1g (snd A)

abstract
  extension : {S G : Group₀} (E : GroupHom S G) (m n : ℕ) →
    Period S m → ((x : fst G) → isInIm E (pos n ℤ[ G ]· x)) → Period G (m · n)
  extension {S} {G} E m n p down x = multiply G x m n ∙ T.rec (GroupStr.is-set (snd G) _ _)
    (λ { (y , eq) → cong (pos m ℤ[ G ]·_) (sym eq) ∙ sym (homPresℤ· E y (pos m))
      ∙ cong (fst E) (p y) ∙ pres1 (snd E) }) (down x)

  along : {G K : Group₀} → (bridge : GroupEquiv G K) (m : ℕ) → Period G m → Period K m
  along {G} {K} bridge m p x = cong (pos m ℤ[ K ]·_) (sym (secEq (fst bridge) x))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom bridge) (invEq (fst bridge) x) (pos m))
    ∙ cong (fst (fst bridge)) (p (invEq (fst bridge) x)) ∙ pres1 (snd bridge)

module On (A : Group₀) (comm : TT.Comm A) (period : Period A 2211840) where
  module L = TT.Torsion A comm
  private
    module H = GroupStr (snd A)
    module D = CRT.On A comm
    module P = D.Split 5 442368 first
    module Q = D.Split 27 16384 second

  project : GroupHom A A
  project = P.projector

  abstract
    formula : (x : fst A) → fst project x ≡ pos 884736 ℤ[ A ]· x
    formula x = sym (multiply A x 2 442368)

    lands : (x : fst A) → pos 5 ℤ[ A ]· fst project x ≡ H.1g
    lands x = P.lands x (period x)

    fixes : (x : fst A) → pos 5 ℤ[ A ]· x ≡ H.1g → fst project x ≡ x
    fixes = P.fixed

    idempotent : (x : fst A) → fst project (fst project x) ≡ fst project x
    idempotent x = P.idempotent x (period x)

    complement : (x : fst A) → pos 442368 ℤ[ A ]· (H.inv (fst project x) H.· x) ≡ H.1g
    complement x = P.complement x (period x)

    odd : (r : ℕ) (x : fst A) → pos (suc (2 · r)) ℤ[ A ]· x ≡ H.1g → pos 135 ℤ[ A ]· x ≡ H.1g
    odd r x p = sym (snd (binary r) A (pos 135 ℤ[ A ]· x)
      (homPresℤ· (L.scale (suc (2 · r))) x (pos 135)
      ∙ cong (pos 135 ℤ[ A ]·_) p ∙ rUnitℤ· A (pos 135)))
      ∙ cong (pos (fst (binary r)) ℤ[ A ]·_) (sym (multiply A x 16384 135) ∙ period x)
      ∙ rUnitℤ· A (pos (fst (binary r)))

  split : GroupEquiv (DirProd (L.group 5) (DirProd (L.group 27) (L.group 16384))) A
  split = compGroupEquiv (product idGroupEquiv Q.equivalence)
    (compGroupEquiv P.equivalence (D.full 2211840 period))

  calculate : GroupEquiv (ℤGroup/ 5) (L.group 5) →
    GroupEquiv (DirProd (ℤGroup/ 5) (DirProd (L.group 27) (L.group 16384))) A
  calculate chart = compGroupEquiv (product chart idGroupEquiv) split
