{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreShuffle where

-- A shuffle in which the first bracket is a literal coextension.
-- Its projection is the prescribed suspension, with sign fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedPathP)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import MooreThirteen using (M; d; q; inc; low)
open import SuspendedClasses using (pointed)
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle
import TodaCoset
open ST using (∣_∣₂)

private
  p : fst (inc ∘∙ d) ≡ fst (const∙ (S₊∙ 13) M)
  p = funExt λ x → sym (P.push x)
  PathOver = PathP (λ i → p i (ptSn 13) ≡ pt M) (snd (inc ∘∙ d)) refl
  exists : T.∥ PathOver ∥₁
  exists = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPathP 1 {A = λ i → p i (ptSn 13) ≡ pt M}
    (isConnectedPath 2 low _ _) _ _))

module With {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ 13)
  (b : S₊∙ (suc n) →∙ S₊∙ (suc m)) where
  module X = NineSpectrumShuffle.At inc d a b
  module C = TodaCoset.For d a b
  pre = Pre.With.At.by b M
  Data : fst C.G → Type₀
  Data x = Σ[ v ∈ (S₊∙ (suc (suc m)) →∙ M) ] (∣ q ∘∙ v ∣₂ ≡ ∣ suspMap m a ∣₂) ×
    (fst pre ∣ v ∣₂ ≡ -π' (suc n) (fst (π'∘∙Hom (suc n) inc) x))

  private
    module Given (s : PathOver) (u : X.R.Left) (v : X.R.Right) where
      y = X.L.coextension u
      path : inc ∘∙ d ≡ const∙ _ _
      path = ΣPathP (p , s)
      same : (z : typ M) → z ≡ fst (X.L.extension path) z
      same (P.inl _) = refl
      same (P.inr x) = refl
      same (P.push x i) = refl

      abstract
        value : Data (X.R.value u v)
        value = y , cong ∣_∣₂ (X.L.lift u) ,
          cong (fst pre) (pointed low y _ (funExt (same ∘ fst y)))
            ∙ X.With.shuffle path u v low

  abstract
    lift-class : (x : fst C.G) → C.B.K.Member x → T.∥ Data x ∥₁
    lift-class x h = T.map2 (λ { s (u , v , t) → subst Data t (Given.value s u v) })
      exists (transport (sym (C.B.agree x)) h)
