{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimaryHurewicz where

-- For a space compared modulo p with a single Moore pair, a map
-- to K(V,d), pV = 0, is detected on p-torsion in degree d.
-- First factor it through the comparison, then read the bottom cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import LoopDetection using (Killed)
open import CellObstruction using (Null)
open import PrimeCofibreTransfer using (Comparison; module On)
open import FirstPostnikov using (projection)
open import ThreeByThree using (Period)
import TorsionLifts
import TorsionFibreLifts
open import FibreCohomology using (pull)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Foundations.Equiv using (_≃_)

module At (l p : ℕ) (F : Pointed₀)
  (c : isConnected (3 + (2 + l)) (typ F)) (t : isOfHLevel (4 + (2 + l)) (typ F))
  (period : Killed p (π'Gr (suc (2 + l)) F)) where
  d = 2 + (2 + l)
  private
    V = Group→AbGroup (π'Gr (suc (2 + l)) F) (π'-comm (2 + l) {A = F})
    pro = projection (suc (2 + l)) F c V (invGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (suc (2 + l)) F)))
    i = fst (fst pro)
    j = elim.isIsoPrecompose i (4 + (2 + l)) (λ _ → typ F , t) (snd pro)
    back = Iso.inv j (idfun _)
    ret : (x : typ F) → back (i x) ≡ x
    ret = funExt⁻ (Iso.sec j (idfun _))

  abstract
    factor : {X Y : Type₀} (f : X → Y) → Comparison p f → (g : X → typ F) →
      Σ[ v ∈ (Y → typ F) ] (v ∘ f ≡ g)
    factor {X} {Y} f test g = back ∘ invEq e (i ∘ g) ,
      funExt λ x → cong back (funExt⁻ (secEq e (i ∘ g)) x) ∙ ret (g x)
      where
      e : (Y → EM V d) ≃ (X → EM V d)
      e = pull f (EM V d) , test V period d

  module Pair (u : S₊∙ d →∙ S₊∙ d) (cy : isConnected 5 (P.cofib (fst u)))
    (yp : Killed p (π'Gr (suc (2 + l)) (P.cofib∙ (fst u)))) where
    Y = P.cofib∙ (fst u)
    b : S₊∙ d →∙ Y
    b = P.inr , cong P.inr (sym (snd u)) ∙ sym (P.push (ptSn d))

    abstract
      bottom : (v : typ Y → typ F) → Null (v ∘ fst b) → Null v
      bottom v = T.map (λ { (z , a) → z , funExt
        (Iso.inv (elim.isIsoPrecompose (fst b) (3 + (2 + l))
          (λ y → (v y ≡ z) , isOfHLevelPath' (3 + (2 + l)) t _ _)
          (inrConnected (3 + (2 + l)) (λ _ → tt) (fst u)
            (isConnected→isConnectedFun (3 + (2 + l)) (sphereConnected d)))) (funExt⁻ a)) })

    module Source {X : Pointed₀} (cx : isConnected 4 (typ X))
      (q : typ X → typ Y) (test : Comparison p q) (g : X →∙ F) where
      G = π'Gr (suc (2 + l)) X
      Silent = (x : fst G) → Period p G x → isInKer (π'∘∙Hom (suc (2 + l)) g) x
      private
        module Based (a : q (pt X) ≡ pt Y) where
          f : X →∙ Y
          f = q , a
          conn : isConnectedFun 4 q
          conn = isConnectedFunCancel' q (λ _ → tt) 4 (isConnected→isConnectedFun 5 cy)
            (isConnected→isConnectedFun 4 cx)
          module L = On p l {A = X} {B = Y} f (isConnectedSubtr 3 2 cy) (conn (pt Y)) test
          module Read (v : typ Y → typ F) (e : v ∘ q ≡ fst g) where
            w : Y →∙ F
            w = v , sym (cong v a) ∙ funExt⁻ e (pt X) ∙ snd g

            abstract
              square : (x : fst G) → fst (π'∘∙Hom (suc (2 + l)) w) (fst L.h x) ≡ fst (π'∘∙Hom (suc (2 + l)) g) x
              square = S.elim (λ _ → S.isSetPathImplicit) λ h →
                TorsionFibreLifts.based (isConnectedSubtr' (2 + l) 3 c) (w ∘∙ (f ∘∙ h)) (g ∘∙ h)
                  (funExt λ y → funExt⁻ e (fst h y))

              vanishes : Silent → Null (fst g)
              vanishes z = T.rec T.squash₁ (λ { (x , h , s) →
                T.map (λ { (y , eq) → y , sym e ∙ cong (_∘ q) eq })
                  (bottom v (CellObstruction.free (w ∘∙ b)
                    (cong (fst (π'∘∙Hom (suc (2 + l)) w)) (sym s) ∙ square x ∙ z x h))) })
                (TorsionLifts.lift L.h p L.divide S.∣ b ∣₂ (yp S.∣ b ∣₂))

      abstract
        detect : Silent → Null (fst g)
        detect z = Tr.rec {n = 1} T.squash₁ (λ a →
          Based.Read.vanishes a (fst h) (snd h) z)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 3 cy) (q (pt X)) (pt Y)))
          where
          h : Σ[ v ∈ (typ Y → typ F) ] (v ∘ q ≡ fst g)
          h = factor q test (fst g)
