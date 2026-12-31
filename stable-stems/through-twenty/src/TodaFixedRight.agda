{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaFixedRight where

-- With the same right nullhomotopy the two Toda representatives
-- differ by precomposition alone, also after replacing the first map
-- by any homotopic map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as V
import HigherStems.Toda as Toda
import TodaTranslation
import StemSeven.EtaPre as P

module At {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
    (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  module A = Toda.Bracket f g h
  module M = TodaTranslation.For f g h
  W = π'Gr (suc n) D
  H = π'Gr (suc m) D
  pre = P.With.At.by h D
  module Y = GroupStr (snd H)

  abstract
    difference : (p r : A.LeftNull) (q : A.RightNull) →
      Σ[ w ∈ fst W ] (fst pre w Y.· A.value (p , q)) ≡ A.value (r , q)
    difference p r q = ∣ u ∣₂ , cong₂ Y._·_
      (cong ∣_∣₂ (cong (u ∘∙_) (sym (P.With.to-normal h))))
      (sym (Y.·IdR _) ∙ cong (A.value (p , q) Y.·_) (sym (cong ∣_∣₂
        (cong (f ∘∙_) (cong M.R.map (lCancel q) ∙ M.R.unit)
          ∙ snd (post∘∙ _ f)))))
      ∙ sym (cong ∣_∣₂ (M.difference p r q q))
      where
      u : S₊∙ (suc (suc n)) →∙ D
      u = M.L.map (sym r ∙ p)

module Compare {m n : ℕ} {C D E Y : Pointed₀}
    (f : C →∙ D) (f' : C →∙ E)
    (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n))
    (r : D →∙ Y) (s : E →∙ Y) where
  module A = Toda.Bracket f g h
  module B = Toda.Bracket f' g h using (LeftNull; value)
  module U = Natural.Post r f g h
  module V₀ = Natural.Post s f' g h using (class-map; left-null; value-natural)
  module W = At (s ∘∙ f') g h

  abstract
    send : ∣ r ∘∙ f ∣₂ ≡ ∣ s ∘∙ f' ∣₂ →
      (p : A.LeftNull) (t : B.LeftNull) (q : A.RightNull) →
      T.∥ Σ[ w ∈ fst W.W ] (fst W.pre w W.Y.· V₀.class-map (B.value (t , q))) ≡
        U.class-map (A.value (p , q)) ∥₁
    send e p t q = T.map (λ z → see z) (Iso.fun ST.PathIdTrunc₀Iso e)
      where
      see : (z : r ∘∙ f ≡ s ∘∙ f') →
        Σ[ w ∈ fst W.W ] (fst W.pre w W.Y.· V₀.class-map (B.value (t , q))) ≡
          U.class-map (A.value (p , q))
      see z = let module P' = V.ReplaceLeft g h z in
        let w , path = W.difference (V₀.left-null t) (P'.left-null (U.left-null p)) q
        in w , cong (fst W.pre w W.Y.·_) (V₀.value-natural (t , q)) ∙ path
          ∙ sym (cong ∣_∣₂ (P'.representative-natural (U.left-null p) q))
          ∙ sym (U.value-natural (p , q))
