{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicColumns where

-- The suspension comparison is natural in the coefficients. Descend
-- a choice of quotient from its top column to the bottom restriction.
open import Cubical.Foundations.Prelude hiding (comp)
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
open import Cubical.HITs.Susp using (toSusp; Susp; Susp∙; north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import SuspensionRestriction as R
open import PointedEmbedding using (based-embedding)
open import BouquetComparison using (pack; packing)

open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM; EMFun-EM→ΩEM+1)
import SuspensionColumns as Columns
import TorsionColumns
import CyclicRestriction
open import CyclicSections using (Kills)
open import FibreCohomology using (pull)

module For (X : Pointed₀) (V : Type₀) (connected : isConnected 3 V)
  (h : typ (Ω (Susp∙ (typ X))) → V) (A : AbGroup ℓ-zero) (I : Type₀)
  (B : I → AbGroup ℓ-zero) (q : (i : I) → AbGroupHom A (B i)) where
  open R.On X V connected using (U; module Extend)
  module D = CyclicRestriction.On A I B q
  module C (G : AbGroup ℓ-zero) = Columns.For.On X V connected h G
  module K (G : AbGroup ℓ-zero) = TorsionColumns.For X V connected h G

  module At (n : ℕ) where
    private
      m = suc (suc n)
      module E = Extend A m
      module Q = D.At (suc n)
      e = Iso-EM-ΩEM+1 {G = A} m

      module Change (i : I) where
        module F = Extend (B i) m
        e' = Iso-EM-ΩEM+1 {G = B i} m
        act = inducedFun-EM (q i)

        add : (x : EM A m) → Iso.fun e' (act m x) ≡ cong (act (suc m)) (Iso.fun e x)
        add x = EMFun-EM→ΩEM+1 {ϕ = q i} m x

        read : (f : typ X → EM A m) → F.read (act m ∘ f) ≡ act (suc m) ∘ E.read f
        read f j north = pt (EM∙ (B i) (suc m))
        read f j south = pt (EM∙ (B i) (suc m))
        read f j (merid x k) = add (f x) j k

        natural : (f : typ X → EM A m) (w : U) →
          F.extend (act m ∘ f) w ≡ act m (E.extend f w)
        natural f w = isoFunInjective e' _ _ (Iso.sec e' _
          ∙ cong₂ _∙_ (cong (λ r → cong r w) (read f)) (add (f (pt X)))
          ∙ sym (cong-∙ (act (suc m)) (cong (E.read f) w) (Iso.fun e (f (pt X))))
          ∙ cong (cong (act (suc m))) (sym (Iso.sec e (cong (E.read f) w ∙ Iso.fun e (f (pt X)))))
          ∙ sym (add (E.extend f w)))

    transform : (i : I) → (V → typ X → EM A m) → V → typ X → EM (B i) m
    transform i f v x = inducedFun-EM (q i) m (f v x)

    module Test (cols : (G : AbGroup ℓ-zero) → C.Below G (suc n)) (ann : Kills (E.compare h) transform) where
      private
        module R' = Q.Along h connected (λ v f z → E.extend f (fst z))
          (isOfHLevelΠ _ (λ _ → hLevelEM A m)) (λ i → typ X → EM (B i) m)
          (λ i v f z → Extend.extend (B i) m f (fst z)) (λ i → inducedFun-EM (q i) m ∘_)
          (λ i v f → funExt λ z → Change.natural i f (fst z))
        module Test' = R'.Test (K.At.loops A (suc n) (cols A))
          (λ i → K.At.loops (B i) (suc n) (cols (B i))) ann
      abstract
        restriction : (v : V) (j : typ X → fiber h v) →
          ((x : typ X) → fst (j x) ≡ toSusp X x) →
          ((w : U) → E.extend (λ _ → pt (EM∙ A m)) w ≡ pt (EM∙ A m)) →
          Kills (pull j (EM A (suc n))) (λ i → inducedFun-EM (q i) (suc n) ∘_)
        restriction v j triangle p = Test'.descend v (λ _ → pt (EM∙ A m))
          (funExt λ z → p (fst z)) j (λ i → subst isEmbedding (sym (funExt λ f → funExt λ x →
            cong (Extend.extend (B i) m f) (triangle x) ∙ Extend.letter (B i) m f x))
            (isEquiv→isEmbedding (snd (idEquiv _))))
