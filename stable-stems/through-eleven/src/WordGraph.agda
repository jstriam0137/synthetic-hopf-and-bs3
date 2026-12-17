{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordGraph where

-- The graph of evaluation. Its target is the half-smash of the
-- space of loops with the original suspension.
open import Cubical.Foundations.Prelude
import Cubical.Data.Sigma
import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Susp using (toSuspPointed; ΩSuspAdjointIso; Susp∙; north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import PointedEmbedding using (based)
import CohomologyEmbedding
import WordSections

data Half (U : Type₀) (A : Pointed₀) : Type₀ where
  base : Half U A
  ins : U → typ A → Half U A
  edge : (x : U) → ins x (pt A) ≡ base

module Over (U : Type₀) (A : Pointed₀) where
  H : Pointed₀
  H = Half U A , base
  ι : U → A →∙ H
  ι x = ins x , edge x

  module At (Z : Pointed₀) where
    pack : (U → A →∙ Z) → H →∙ Z
    fst (pack g) base = pt Z
    fst (pack g) (ins x a) = fst (g x) a
    fst (pack g) (edge x i) = snd (g x) i
    snd (pack g) = refl

    unpack : (H →∙ Z) → U → A →∙ Z
    unpack f x = f ∘∙ ι x

    abstract
      packing : isEquiv pack
      packing = isoToIsEquiv (iso pack unpack recover forget)
        where
        recover : (f : H →∙ Z) → pack (unpack f) ≡ f
        fst (recover f i) base = snd f (~ i)
        fst (recover f i) (ins x a) = fst f (ins x a)
        fst (recover f i) (edge x j) = compPath-filler (cong (fst f) (edge x)) (snd f) (~ i) j
        snd (recover f i) j = snd f (~ i ∨ j)
        forget : (g : U → A →∙ Z) → unpack (pack g) ≡ g
        forget g = funExt λ x → Cubical.Data.Sigma.ΣPathP
          (refl , sym (Cubical.Foundations.GroupoidLaws.rUnit (snd (g x))))

module For (X : Pointed₀) (c : isConnected 3 (typ (Ω (Susp∙ (typ X))))) where
  R = Susp∙ (typ X)
  B = Ω R
  Q = Susp∙ (typ B)
  module H = Over (typ B) R

  word : B →∙ Ω H.H
  fst word b = fst (Ω→ (H.ι b)) b
  snd word = snd (Ω→ (H.ι refl))

  graph : Q →∙ H.H
  graph = Iso.fun ΩSuspAdjointIso word

  module At (Z : Pointed₀) where
    module W = WordSections.On B (Ω Z) c (R →∙ Z) Ω→
    module P = H.At Z
    pre : (H.H →∙ Z) → Q →∙ Z
    pre = based north (fst graph) Z
    out : (B →∙ Ω Z) ≃ (Q →∙ Z)
    out = isoToEquiv ΩSuspAdjointIso

    abstract
      square : (g : typ B → R →∙ Z) → pre (P.pack g) ≡ fst out (W.compare g)
      square g = Cubical.Data.Sigma.ΣPathP (refl , Cubical.Foundations.GroupoidLaws.rUnit refl)
        ∙ sym (Iso.sec ΩSuspAdjointIso (P.pack g ∘∙ graph))
        ∙ cong (fst out) (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ b →
          Ω→∘ (P.pack g) graph (fst (toSuspPointed B) b)
          ∙ cong (fst (Ω→ (P.pack g))) (cong (λ h → fst h b) (Iso.ret ΩSuspAdjointIso word))
          ∙ sym (Ω→∘ (P.pack g) (H.ι b) b)
          ∙ cong (λ h → fst (Ω→ h) b)
            (Cubical.Data.Sigma.ΣPathP (refl , sym (Cubical.Foundations.GroupoidLaws.rUnit (snd (g b)))))))

      compare : isEquiv pre → isEquiv W.compare
      compare e = lCancelIsEquiv (fst out) W.compare
        (subst isEquiv (funExt square) (snd (compEquiv (P.pack , P.packing) (pre , e)))) (snd out)

  module With (A : AbGroup ℓ-zero) where
    module C = CohomologyEmbedding.On (fst graph) A
    private
      constant : {Z : Type₀} → isSet Z → (f : Half (typ B) R → Z) → (x : typ H.H) → f base ≡ f x
      constant s f base = refl
      constant s f (ins b north) = sym (cong f (edge b))
      constant s f (ins b south) = sym (cong f (edge b)) ∙ cong f (cong (ins b) (merid (pt X)))
      constant s f (ins b (merid x i)) = isProp→PathP
        (λ j → s (f base) (f (ins b (merid x j)))) (constant s f (ins b north))
        (constant s f (ins b south)) i
      constant s f (edge b i) = isProp→PathP (λ j → s (f base) (f (edge b j)))
        (sym (cong f (edge b))) refl i

    module Degree (n : ℕ) where
      Z = EM∙ A (suc n)
      module D = At Z

      private
        inp = compEquiv (isoToEquiv (ST.setTruncIso (equivToIso (D.P.pack , D.P.packing))))
          (invEquiv (fst (coHom≅coHomRed n A H.H)))
        out = compEquiv (isoToEquiv (ST.setTruncIso (equivToIso D.out)))
          (invEquiv (fst (coHom≅coHomRed n A Q)))
      abstract
        column : isEquiv (ST.map D.W.compare) → isEquiv (C.H (suc n))
        column e = rCancelIsEquiv (C.H (suc n)) (fst inp)
          (subst isEquiv (sym (funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ g →
            cong ST.∣_∣₂ (cong fst (D.square g))))) (snd (compEquiv (_ , e) out))) (snd inp)

    abstract
      initial : isEquiv (C.H 0)
      initial = snd (isoToEquiv (ST.setTruncIso (iso (C.R 0) (λ g _ → g north)
        (λ g → funExt (flat g)) (λ f → funExt (constant (hLevelEM A 0) f)))))
        where
        flat : (g : typ Q → EM A 0) → (q : typ Q) → g north ≡ g q
        flat g north = refl
        flat g south = cong g (merid refl)
        flat g (merid p i) = isProp→PathP (λ k → hLevelEM A 0 _ (g (merid p k)))
          refl (cong g (merid refl)) i

      promote : (n : ℕ) → C.All n → isEquiv (At.W.compare (EM∙ A n))
      promote n a = At.compare (EM∙ A n)
        (snd (Cubical.Data.Sigma.Σ-cong-equiv-fst {B = λ f → f north ≡ snd (EM∙ A n)} (C.R n , C.equivalence n a)))
