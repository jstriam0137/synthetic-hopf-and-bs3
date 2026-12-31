{-# OPTIONS --safe --cubical --guardedness #-}
module TodaPreimage where

-- A left-hand null projection of a bracket forces its image to
-- factor through the suspended last map. Conversely any such
-- summand can be added to a bracket representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as V
import TodaIndeterminacy
import TodaNullFactor
import StemSeven.EtaPre as P
open ST using (∣_∣₂)

module At {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
  (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  module A = TodaIndeterminacy.Spheres f g h
  module B = A.Triple
  module Y = GroupStr (snd (π'Gr (suc m) D))
  abstract
    shift : (p : B.Left) (q : B.Right) (u : S₊∙ (suc (suc n)) →∙ D) →
      B.InBracket (fst (P.With.At.by h D) ∣ u ∣₂ Y.· B.value p q)
    shift p q u = transport (sym (A.agree _))
      (subst A.K.Member path (A.closed (T.∣ (p , q) , refl ∣₁) u (const∙ _ _)))
      where
      path : A.shift (A.K.value (p , q)) u (const∙ _ _) ≡
        fst (P.With.At.by h D) ∣ u ∣₂ Y.· B.value p q
      path = cong₂ Y._·_ (cong ∣_∣₂ (cong (u ∘∙_) (P.With.to-normal h)))
        (cong (A.K.value (p , q) Y.·_) (cong ∣_∣₂ (snd (post∘∙ _ f))) ∙ Y.·IdR _ ∙ sym (A.compare p q))

  module Post {E : Pointed₀} (a : D →∙ E) where
    module N = Natural.Post a f g h using (left-null; representative-natural)
    module Z = TodaNullFactor.At {E = E} g h using (module Entry)
    pre = P.With.At.by h E
    post = π'∘∙Hom (suc m) a
    abstract
      factor : ∣ a ∘∙ f ∣₂ ≡ ∣ const∙ C E ∣₂ → (p : B.Left) (q : B.Right) →
        T.∥ Σ[ u ∈ (S₊∙ (suc (suc n)) →∙ E) ] fst pre ∣ u ∣₂ ≡ fst post (B.value p q) ∥₁
      factor e p q = T.map (λ (z : a ∘∙ f ≡ const∙ C E) →
        let module R = V.ReplaceLeft g h z
            module M = Z.Entry (R.left-null (N.left-null p)) q
        in M.k , cong ∣_∣₂ (cong (M.k ∘∙_) (sym (P.With.to-normal h)) ∙ M.path
          ∙ sym (R.representative-natural (N.left-null p) q)
          ∙ sym (N.representative-natural p q)) ∙ cong (fst post) (sym (A.compare p q)))
        (Iso.fun ST.PathIdTrunc₀Iso e)
