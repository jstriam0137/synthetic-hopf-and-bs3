{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnitCoefficients where

-- A degree coprime to p induces an equivalence on the entire
-- mapping type into every Eilenberg–Mac Lane space killed by p.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv; isContr→Iso')
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; ·-comm)
open import Cubical.Data.Nat.Order using (_≟_; _<_; lt; eq; gt; suc-≤-suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed; coHomFun∙; coHom)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; GroupIso→GroupEquiv; compGroupEquiv)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.MiddleOrder using (Degree)
open import FibreCohomology using (Acyclic; pull)
open import LoopDetection using (Killed)
import CofibreAcyclic
import CohomologyEmbedding
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff
open IsGroupHom

private
  module Scalar (G : Group₀) (p : ℕ) (killed : Killed p G) where
    module A = GroupStr (snd G)
    involutive = GroupTheory.invInv G
    abstract
      positive : (m : ℕ) → Inverse p m → isEquiv (pos m ℤ[ G ]·_)
      positive m (j , inv) = isoToIsEquiv (iso (pos m ℤ[ G ]·_) (pos j ℤ[ G ]·_)
        (λ x → sym (multiply G x m j) ∙ cong (λ n → pos n ℤ[ G ]· x) (·-comm m j)
          ∙ multiply G x j m ∙ inv G x (killed x))
        (λ x → inv G x (killed x)))

      signed : (k : ℤ) → Inverse p (abs k) → isEquiv (k ℤ[ G ]·_)
      signed (pos m) i = positive m i
      signed (negsuc m) i = subst isEquiv (sym (funExt (ℤ·-negsuc G m)))
        (snd (compEquiv (_ , positive (suc m) i)
          (A.inv , isoToIsEquiv (iso A.inv A.inv involutive involutive))))

module At (n p m : ℕ) (i : Inverse p m) (f : S₊∙ (2 + n) →∙ S₊∙ (2 + n))
  (degree : Degree (suc n) f m) (A : AbGroup ℓ-zero) (killed : Killed p (AbGroup→Group A)) where
  private
    d = 2 + n
    X = S₊∙ d
    G = π'Gr (suc n) (EM∙ A d)
    module C = CohomologyEmbedding.On (fst f) A
    coefficients : GroupEquiv (AbGroup→Group A) G
    coefficients = invGroupEquiv (compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) (EM∙ A d)))
      (Coeff.Coefficients.EM-homotopy-equivalence A n))

    abstract
      small : Killed p G
      small v = let u = invEq (fst coefficients) v
                    j = GroupEquiv→GroupHom coefficients
        in cong (pos p ℤ[ G ]·_) (sym (secEq (fst coefficients) v))
         ∙ sym (homPresℤ· j u (pos p)) ∙ cong (fst j) (killed u) ∙ pres1 (snd j)

      acts : (v : fst G) → coHomFun∙ {G = A} d f v ≡ fst degree ℤ[ G ]· v
      acts = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong (fst (π'∘∙Hom (suc n) u)) (snd (snd degree))
          ∙ homPresℤ· (π'∘∙Hom (suc n) u) S.∣ idfun∙ X ∣₂ (fst degree)
          ∙ cong (fst degree ℤ[ G ]·_) (cong S.∣_∣₂ (∘∙-idˡ u))

      middle : isEquiv (C.H d)
      middle = rCancelIsEquiv (C.H d) (fst forget)
        (subst isEquiv (sym (funExt square)) (snd (compEquiv (coHomFun∙ {G = A} d f , reduced) forget))) (snd forget)
        where
        forget : fst G ≃ coHom d A (typ X)
        forget = invEquiv (fst (coHom≅coHomRed (suc n) A X))
        square : (v : fst G) → C.H d (fst forget v) ≡ fst forget (coHomFun∙ {G = A} d f v)
        square = S.elim (λ _ → S.isSetPathImplicit) λ _ → refl
        reduced : isEquiv (coHomFun∙ {G = A} d f)
        reduced = subst isEquiv (sym (funExt acts)) (Scalar.signed G p small (fst degree)
          (subst (Inverse p) (sym (fst (snd degree))) i))

      lower : (k : ℕ) → k < d → isEquiv (C.H k)
      lower k t = isoToIsEquiv (S.setTruncIso (iso (C.R k) (λ v _ → v (pt X)) base-law
        (λ v → funExt (λ x → path v (fst f (pt X)) x))))
        where
        conn : isConnected (2 + k) (typ X)
        conn = let a , t' = suc-≤-suc t in isConnectedSubtr (2 + k) a
          (subst (λ j → isConnected j (typ X)) (sym t') (sphereConnected d))
        path : (v : typ X → EM A k) (x y : typ X) → v x ≡ v y
        path v x y = cong (T.rec (hLevelEM A k) v)
          (isContr→isProp conn T.∣ x ∣ₕ T.∣ y ∣ₕ)
        base-law : (v : typ X → EM A k) → (λ _ → v (pt X)) ≡ v
        base-law v = funExt (path v (pt X))

      upper : (k : ℕ) → d < k → isEquiv (C.H k)
      upper k (l , e) = isoToIsEquiv (isContr→Iso' c c (C.H k))
        where
        c : isContr (coHom k A (typ X))
        c = subst (λ j → isContr (coHom j A (typ X))) (sym (+-suc l d) ∙ e)
          (isContr-Hᵐ⁺ⁿ[Sⁿ,G] A (suc n) l)

      term : (k : ℕ) → isEquiv (C.H k)
      term k with k ≟ d
      ... | lt h = lower k h
      ... | eq h = subst (λ t → isEquiv (C.H t)) (sym h) middle
      ... | gt h = upper k h

    all : (k : ℕ) → C.All k
    all zero = term zero
    all (suc k) = all k , term (suc k)

  abstract
    equivalence : (k : ℕ) → isEquiv (pull (fst f) (EM A k))
    equivalence k = C.equivalence k (all k)

    acyclic : (k : ℕ) → Acyclic (P.cofib (fst f)) A k
    acyclic k = CofibreAcyclic.Along.Maps.contract (fst f) (EM A k) (equivalence k)
