{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionColumns where

-- Package any initial interval of column equivalences, including the
-- last degree, as an embedding of the James comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding; lCancelEmbedding; isEmbedding-∘)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.HITs.Bouquet.Base
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp using (toSusp; Susp; north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun; module elim)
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

-- The universal word maps ΩΣX into the loops on a bouquet indexed
-- by V × X. Its last letter records the value at the basepoint of X.
module For (X : Pointed₀) (V : Type₀) (connected : isConnected 3 V) where
  open R.On X V connected using (U; module Extend)

  Index = V × typ X

  letter : V → Susp (typ X) → Bouquet Index
  letter v north = base
  letter v south = base
  letter v (merid x i) = loop (v , x) i

  word : (U → V) → U → Path (Bouquet Index) base base
  word h w = cong (letter (h w)) w ∙ loop (h w , pt X)

  map : (U → V) → Bouquet U → Bouquet Index
  map h = fst (pack {Z = Bouquet∙ Index} (word h))

  module Represent (A : AbGroup ℓ-zero) (n : ℕ) (h : U → V) where
    module E = Extend A n
    Z = EM∙ A (suc n)
    e = Iso-EM-ΩEM+1 {G = A} n
    input : (V → typ X → E.Y) → Bouquet∙ Index →∙ Z
    input t = pack (λ a → Iso.fun e (t (fst a) (snd a)))
    output : (U → E.Y) → Bouquet∙ U →∙ Z
    output t = pack (λ w → Iso.fun e (t w))
    pre : (Bouquet∙ Index →∙ Z) → Bouquet∙ U →∙ Z
    pre (g , p) = (λ x → g (map h x)) , p

    private
      read-path : (t : V → typ X → E.Y) (v : V) →
        (λ a → fst (input t) (letter v a)) ≡ E.read (t v)
      read-path t v = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

      natural : (t : V → typ X → E.Y) (w : U) →
        cong (fst (input t)) (word h w) ≡ Iso.fun e (E.compare h t w)
      natural t w = cong-∙ (fst (input t)) (cong (letter (h w)) w) (loop (h w , pt X))
        ∙ cong (_∙ Iso.fun e (t (h w) (pt X))) (cong (λ g → cong g w) (read-path t (h w)))
        ∙ sym (Iso.sec e _)

    square : (t : V → typ X → E.Y) → pre (input t) ≡ output (E.compare h t)
    fst (square t i) base = pt Z
    fst (square t i) (loop w j) = natural t w i j
    snd (square t i) = refl

    inputs : isEquiv input
    inputs = snd (compEquiv (isoToEquiv transform) (pack , packing))
      where
      transform : Iso (V → typ X → E.Y) (Index → typ (Ω Z))
      Iso.fun transform t x = Iso.fun e (t (fst x) (snd x))
      Iso.inv transform g v x = Iso.inv e (g (v , x))
      Iso.sec transform g = funExt λ x → Iso.sec e _
      Iso.ret transform t = funExt λ v → funExt λ x → Iso.ret e _

    outputs : isEquiv output
    outputs = snd (compEquiv (equivΠCod (λ (_ : U) → isoToEquiv e)) (pack , packing))

    descend : isEmbedding pre → isEmbedding (E.compare h)
    descend emb = lCancelEmbedding output (E.compare h)
      (subst isEmbedding (funExt square) (isEmbedding-∘ {f = pre} {h = input} emb
        (isEquiv→isEmbedding inputs))) (isEquiv→isEmbedding outputs)

  module On (h : U → V) (A : AbGroup ℓ-zero) where
    module P = C.On (map h) A

    column : (n : ℕ) → S.∥ (V → typ X → EM A n) ∥₂ → S.∥ (U → EM A n) ∥₂
    column n = S.map (Extend.compare A n h)

    Below : ℕ → Type₀
    Below zero = isEquiv (column zero)
    Below (suc n) = Below n × isEquiv (column (suc n))

    -- In the connectivity range the diagonal on one-letter words suffices.
    module Initial (k : ℕ) (letters : isConnectedFun (suc (suc k)) (toSusp X))
      (high : isConnected (suc (suc k)) V) where
      low : (n : ℕ) → isOfHLevel (suc (suc k)) (EM A n) → isEquiv (column n)
      low n level = snd (set-map (Extend.compare A n h)
        (lCancelIsEquiv restrict (Extend.compare A n h)
          (subst isEquiv (sym triangle) (isoToIsEquiv diagonal)) pre-equiv))
        where
        Y = EM A n
        σ = toSusp X
        restrict : (U → Y) → typ X → Y
        restrict g x = g (σ x)
        pre-equiv : isEquiv restrict
        pre-equiv = elim.isEquivPrecompose σ (suc (suc k)) (λ _ → Y , level)
          letters
        diagonal : Iso (V → typ X → Y) (typ X → Y)
        Iso.fun diagonal t x = t (h (σ x)) x
        Iso.inv diagonal g _ = g
        Iso.sec diagonal g = refl
        Iso.ret diagonal t = funExt λ v → funExt λ x →
          cong (T.rec level (λ z → t z x)) (isContr→isProp
            high
            T.∣ h (σ x) ∣ₕ T.∣ v ∣ₕ)
        triangle : restrict ∘ Extend.compare A n h ≡ Iso.fun diagonal
        triangle = funExt λ t → funExt λ x → Extend.letter A n (t (h (σ x))) x

      private
        level : (n r : ℕ) → r + n ≡ k → isOfHLevel (2 + k) (EM A n)
        level n r e = subst (λ m → isOfHLevel m (EM A n))
          (+-suc r (suc n) ∙ cong suc (+-suc r n) ∙ cong (2 +_) e)
          (isOfHLevelPlus r (hLevelEM A n))

        range : (n r : ℕ) → r + n ≡ k → Below n
        range zero r e = low 0 (level 0 r e)
        range (suc n) r e = range n (suc r) (sym (+-suc r n) ∙ e) ,
          low (suc n) (level (suc n) r e)

      through : Below k
      through = range k 0 refl

    -- Evaluation at the basepoint and the family of pointed maps
    -- are the two parts of the source of a positive-degree column.
    product : (n : ℕ) → isContr S.∥ (V → EM A n) ∥₂
      → isContr S.∥ (V → (X →∙ EM∙ A n)) ∥₂
      → isContr S.∥ (V → typ X → EM A n) ∥₂
    product n ev b = S.∣ z ∣₂ , S.elim (λ _ → S.isSetPathImplicit) null
      where
      Y = EM∙ A n
      z : V → typ X → typ Y
      z _ _ = pt Y
      underlying : (V → X →∙ Y) → V → typ X → typ Y
      underlying g v = fst (g v)
      null : (f : V → typ X → typ Y) → S.∣ z ∣₂ ≡ S.∣ f ∣₂
      null f = PT.rec (S.squash₂ _ _) (λ p → cong (S.map underlying)
        (isContr→isProp b S.∣ (λ _ → const∙ _ Y) ∣₂
          S.∣ (λ v → f v , funExt⁻ p v) ∣₂))
        (Iso.fun S.PathIdTrunc₀Iso
          (isContr→isProp ev S.∣ (λ v → f v (pt X)) ∣₂ S.∣ (λ _ → pt Y) ∣₂))

    vanishing : (n : ℕ) → isContr S.∥ (V → EM A n) ∥₂
      → isContr S.∥ (V → (X →∙ EM∙ A n)) ∥₂
      → isContr S.∥ (U → EM A n) ∥₂ → isEquiv (column n)
    vanishing n p q r = isoToIsEquiv (iso (column n) (λ _ → fst c)
      (λ _ → isContr→isProp r _ _) (snd c))
      where
      c = product n p q

    -- Level zero is independent of h. The spaces of indices do not
    -- need to be sets or even connected.
    private
      base-iso : Iso (Bouquet Index → EM A 0) (Bouquet U → EM A 0)
      Iso.fun base-iso = P.R 0
      Iso.inv base-iso g _ = g base
      Iso.sec base-iso g = funExt (constant-on (hLevelEM A 0) g)
      Iso.ret base-iso g = funExt (constant-on (hLevelEM A 0) g)

      module Degree (n : ℕ) where
        module M = Represent A n h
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
      embedding : (n : ℕ) → Below n → isEmbedding (Extend.compare A n h)
      embedding n p = Represent.descend A n h
        (based-embedding base (map h) (EM∙ A (suc n))
          (isEquiv→isEmbedding (P.equivalence (suc n) (all n p))))
