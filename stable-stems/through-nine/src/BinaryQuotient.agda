{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryQuotient where

-- A quotient of G × C₂ with kernel of size at most two is identified
-- by the first factor as soon as the second factor maps to zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast; fzero≠fone)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
  using (GroupHom; GroupEquiv; IsGroupHom; isInKer; isInjective; isSurjective; BijectionIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupEquiv→GroupHom; makeIsGroupHom; compGroupHom; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import StemThree.FiniteFamilyBound using (Bound; Labels)
open import StemSeven.JamesDescent using (module Tiny)

private
  C₂ = ℤGroup/ 2
  module C = GroupStr (snd C₂)
  open IsGroupHom

module Drop (G B D : Group₀) (e : GroupEquiv (DirProd G C₂) B)
  (p : GroupHom B D) (onto : isSurjective p) (bound : Bound 2 (fst (kerGroup p)))
  (kill : isInKer p (fst (fst e) (GroupStr.1g (snd G) , (1 , tt)))) where

  private
    module G = GroupStr (snd G)
    module D = GroupStr (snd D)
    f = compGroupHom (GroupEquiv→GroupHom e) p

    include : GroupHom G (DirProd G C₂)
    fst include x = x , C.1g
    snd include = makeIsGroupHom λ x y → ≡-× refl (sym (C.·IdR C.1g))

    restrict = compGroupHom include f

    abstract
      trivial : (b : fst C₂) → isInKer f (G.1g , b)
      trivial = ℤ/2-elim {A = λ b → isInKer f (G.1g , b)} (pres1 (snd f)) kill

      forget : (x : fst G) (b : fst C₂) → fst restrict x ≡ fst f (x , b)
      forget x b = sym (D.·IdR _) ∙ cong (fst restrict x D.·_) (sym (trivial b))
        ∙ sym (pres· (snd f) (x , C.1g) (G.1g , b))
        ∙ cong (fst f) (≡-× (G.·IdR x) (C.·IdL b))

      covers : isSurjective restrict
      covers y = T.map (λ { (z , r) → fst (invEq (fst e) z) ,
        forget _ _ ∙ cong (fst p) (secEq (fst e) z) ∙ r }) (onto y)

      -- Among the three kernel elements (1,0), (x,0), (1,1) the
      -- repeated pair determines x, by projection onto G or C₂.
      faithful : isInjective restrict
      faithful x k = T.rec (G.is-set _ _) (λ { (l , q) →
        cases (l , q) (Tiny.repeated (l fzero) (l fone) (l flast)) }) (bound 3 family)
        where
        family : Fin 3 → fst (kerGroup p)
        family (0 , _) = fst (fst e) (G.1g , C.1g) , pres1 (snd f)
        family (1 , _) = fst (fst e) (x , C.1g) , k
        family (2 , _) = fst (fst e) (G.1g , (1 , tt)) , kill
        family (suc (suc (suc n)) , q) = Empty.rec q

        recover : {u v : fst (DirProd G C₂)} → fst (fst e) u ≡ fst (fst e) v → u ≡ v
        recover {u} {v} q = sym (retEq (fst e) u) ∙ cong (invEq (fst e)) q ∙ retEq (fst e) v

        cases : ((l , q) : Labels 2 family) →
          (l fzero ≡ l fone) ⊎ ((l fone ≡ l flast) ⊎ (l fzero ≡ l flast)) → x ≡ G.1g
        cases (l , q) (inl r) = sym (cong fst (recover (cong fst (q fzero fone r))))
        cases (l , q) (inr (inl r)) = cong fst (recover (cong fst (q fone flast r)))
        cases (l , q) (inr (inr r)) = Empty.rec
          (fzero≠fone (cong snd (recover (cong fst (q fzero flast r)))))

    bijection : BijectionIso G D
    BijectionIso.fun bijection = restrict
    BijectionIso.inj bijection = faithful
    BijectionIso.surj bijection = covers

  equivalence : GroupEquiv G D
  equivalence = BijectionIsoToGroupEquiv bijection

  formula : (x : fst G) → fst (fst equivalence) x ≡ fst p (fst (fst e) (x , C.1g))
  formula x = refl

  project : (x : fst G) (b : fst C₂) → fst p (fst (fst e) (x , b)) ≡ fst (fst equivalence) x
  project x b = sym (forget x b)
