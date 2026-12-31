{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TorsionProduct where

-- Restriction of a splitting to its subgroup killed by n.
-- The equivalence remembers both inclusions definitionally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At (n : ℕ) {A B G : Group₀} (a : Comm A) (b : Comm B) (c : Comm G)
  (e : GroupEquiv (DirProd A B) G) where
  module X = Torsion A a n
  module Y = Torsion B b n
  module Z = Torsion G c n
  private
    H = DirProd A B
    U = DirProd X.group Y.group
    p : GroupHom H A
    p = fst , makeIsGroupHom λ _ _ → refl
    q : GroupHom H B
    q = snd , makeIsGroupHom λ _ _ → refl
    up = GroupEquiv→GroupHom e
    down = GroupEquiv→GroupHom (invGroupEquiv e)

    to : fst U → fst Z.group
    to ((x , r) , (y , s)) = fst up (x , y) , send {n = n} up (x , y)
      (≡-× (homPresℤ· p (x , y) (pos n) ∙ r)
        (homPresℤ· q (x , y) (pos n) ∙ s))

    from : fst Z.group → fst U
    from (z , t) = (fst (fst down z) , send {n = n} (compGroupHom down p) z t) ,
                    (snd (fst down z) , send {n = n} (compGroupHom down q) z t)

  chart : GroupEquiv U Z.group
  chart = isoToEquiv (iso to from (λ z → kerGroup≡ Z.scale (secEq (fst e) (fst z)))
    (λ { ((x , _) , (y , _)) → ≡-× (kerGroup≡ X.scale (cong fst (retEq (fst e) (x , y))))
      (kerGroup≡ Y.scale (cong snd (retEq (fst e) (x , y)))) })) ,
      makeIsGroupHom (λ u v → kerGroup≡ Z.scale
        (pres· (snd e) (fst (fst u) , fst (snd u)) (fst (fst v) , fst (snd v))))

module Line (n : ℕ) {A G : Group₀} (c : Comm G) (l : GroupHom A G)
  (mono : isInjective l) (member : (i : fst A) → Period n G (fst l i))
  (cover : (x : fst G) → Period n G x → Σ[ i ∈ fst A ] fst l i ≡ x) where
  module X = Torsion G c n
  private
    to : fst A → fst X.group
    to i = fst l i , member i
    from : fst X.group → fst A
    from z = fst (cover (fst z) (snd z))

  chart : GroupEquiv A X.group
  chart = isoToEquiv (iso to from (λ z → kerGroup≡ X.scale (snd (cover (fst z) (snd z))))
      (λ i → isInjective→isMono l mono (snd (cover (fst l i) (member i))))) ,
    makeIsGroupHom (λ i j → kerGroup≡ X.scale (pres· (snd l) i j))
