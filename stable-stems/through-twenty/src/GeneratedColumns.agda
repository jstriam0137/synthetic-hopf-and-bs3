{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GeneratedColumns where

-- A family of columns indexed by Ix is represented by one map to
-- the loop space of the bouquet on Ix. This includes James splittings
-- with more than one sphere in the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding; lCancelEmbedding; isEmbedding-∘)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Bouquet.Base
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (module elim)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import SuspensionRestriction as R
open import PointedEmbedding using (based-embedding)
open import BouquetComparison using (pack; packing)
import CohomologyEmbedding as C

private
  forget : (X : Pointed₀) (A : AbGroup ℓ-zero) (n : ℕ) →
    S.∥ X →∙ EM∙ A (suc n) ∥₂ ≃ S.∥ (typ X → EM A (suc n)) ∥₂
  forget X A n = invEquiv (fst (coHom≅coHomRed n A X))

  set-map : {X Y : Type₀} (f : X → Y) → isEquiv f → S.∥ X ∥₂ ≃ S.∥ Y ∥₂
  set-map f e = isoToEquiv (S.setTruncIso (equivToIso (f , e)))

  constant-on : {X Z : Type₀} → isSet Z → (g : Bouquet X → Z) → (z : Bouquet X) → g base ≡ g z
  constant-on c g base = refl
  constant-on c g (loop x i) = isProp→PathP (λ j → c (g base) (g (loop x j))) refl refl i

Loop : Type₀ → Type₀
Loop Ix = typ (Ω (Bouquet∙ Ix))

module Read (A : AbGroup ℓ-zero) (n : ℕ) {Ix : Type₀} where
  Y = EM A n
  Z = EM∙ A (suc n)
  e = Iso-EM-ΩEM+1 {G = A} n
  interpret : (Ix → Y) → Bouquet Ix → typ Z
  interpret f = fst (pack {Z = Z} (λ i → Iso.fun e (f i)))
  evaluate : (Ix → Y) → Loop Ix → Y
  evaluate f w = Iso.inv e (cong (interpret f) w)

module For {U V Ix : Type₀} (word : U → Loop Ix) (h : U → V) where
  Index = V × Ix
  label : V → Bouquet Ix → Bouquet Index
  label v base = base
  label v (loop i j) = loop (v , i) j

  map : Bouquet U → Bouquet Index
  map = fst (pack {Z = Bouquet∙ Index} (λ w → cong (label (h w)) (word w)))

  compare : (A : AbGroup ℓ-zero) (n : ℕ) → (V → Ix → EM A n) → U → EM A n
  compare A n t w = Read.evaluate A n (t (h w)) (word w)

  private
    module Represent (A : AbGroup ℓ-zero) (n : ℕ) where
      module E = Read A n {Ix}
      open E using (e; Z)
      input : (V → Ix → E.Y) → Bouquet∙ Index →∙ Z
      input t = pack (λ a → Iso.fun e (t (fst a) (snd a)))
      output : (U → E.Y) → Bouquet∙ U →∙ Z
      output t = pack (λ w → Iso.fun e (t w))
      pre : (Bouquet∙ Index →∙ Z) → Bouquet∙ U →∙ Z
      pre (g , p) = (λ x → g (map x)) , p

      path : (t : V → Ix → E.Y) (v : V) →
        (λ a → fst (input t) (label v a)) ≡ E.interpret (t v)
      path t v = funExt λ { base → refl ; (loop i j) → refl }

      square : (t : V → Ix → E.Y) → pre (input t) ≡ output (compare A n t)
      fst (square t i) base = pt Z
      fst (square t i) (loop w j) =
        ((λ k r → path t (h w) k (word w r)) ∙ sym (Iso.sec e _)) i j
      snd (square t i) = refl

      inputs : isEquiv input
      inputs = snd (compEquiv (isoToEquiv transform) (pack , packing))
        where
        transform : Iso (V → Ix → E.Y) (Index → typ (Ω Z))
        Iso.fun transform t x = Iso.fun e (t (fst x) (snd x))
        Iso.inv transform g v x = Iso.inv e (g (v , x))
        Iso.sec transform g = funExt λ x → Iso.sec e _
        Iso.ret transform t = funExt λ v → funExt λ x → Iso.ret e _

      outputs : isEquiv output
      outputs = snd (compEquiv (equivΠCod (λ (_ : U) → isoToEquiv e)) (pack , packing))

      descend : isEmbedding pre → isEmbedding (compare A n)
      descend emb = lCancelEmbedding output (compare A n)
        (subst isEmbedding (funExt square) (isEmbedding-∘ {f = pre} {h = input} emb
          (isEquiv→isEmbedding inputs))) (isEquiv→isEmbedding outputs)

  module On (A : AbGroup ℓ-zero) where
    private module P = C.On map A

    column : (n : ℕ) → S.∥ (V → Ix → EM A n) ∥₂ → S.∥ (U → EM A n) ∥₂
    column n = S.map (compare A n)

    Below : ℕ → Type₀
    Below zero = isEquiv (column zero)
    Below (suc n) = Below n × isEquiv (column (suc n))

    -- Level zero is independent of h. The spaces of indices do not
    -- need to be sets or even connected.
    private
      base-iso : Iso (Bouquet Index → EM A 0) (Bouquet U → EM A 0)
      Iso.fun base-iso = P.R 0
      Iso.inv base-iso g _ = g base
      Iso.sec base-iso g = funExt (constant-on (hLevelEM A 0) g)
      Iso.ret base-iso g = funExt (constant-on (hLevelEM A 0) g)

      module Degree (n : ℕ) where
        module M = Represent A n
        input = compEquiv (set-map M.input M.inputs) (forget (Bouquet∙ Index) A n)
        output = compEquiv (set-map M.output M.outputs) (forget (Bouquet∙ U) A n)

        natural : P.H (suc n) ∘ fst input ≡ fst output ∘ column n
        natural = funExt (S.elim (λ _ → S.isSetPathImplicit) λ t →
          cong S.∣_∣₂ (cong fst (M.square t)))

        iso-column : isEquiv (column n) → isEquiv (P.H (suc n))
        iso-column e = rCancelIsEquiv (P.H (suc n)) (fst input)
          (subst isEquiv (sym natural) (snd (compEquiv (column n , e) output))) (snd input)

    private
      all : (n : ℕ) → Below n → P.All (suc n)
      all zero e = isoToIsEquiv (S.setTruncIso base-iso) , Degree.iso-column 0 e
      all (suc n) (p , e) = all n p , Degree.iso-column (suc n) e

    abstract
      embedding : (n : ℕ) → Below n → isEmbedding (compare A n)
      embedding n p = Represent.descend A n
        (based-embedding base map (EM∙ A (suc n))
          (isEquiv→isEmbedding (P.equivalence (suc n) (all n p))))
