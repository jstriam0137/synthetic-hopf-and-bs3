{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DivisibleImage where

-- An exact pair A → B → D with a divisible quotient lets one count
-- the part prime to n already on A. The target need not be finite.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero) renaming (_·_ to _*_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInIm; isInKer; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; pair-label; pair-label-injective)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineJamesRange using (pow2)
open IsGroupHom

join : {A B C D G : Type₀} {m n : ℕ} (u : A → C) (v : B → D) (f : C → D → G) →
  ImageBound m u → ImageBound n v → ImageBound {A = A × B} (m * n) (λ (a , b) → f (u a) (v b))
join {m = m} {n} u v f small left l g = T.map2
  (λ { (c , p) (e , q) → (λ i → pair-label (c i , e i)) , λ i j h →
    let both = pair-label-injective {m = m} {n = n} {a = c i , e i} {b = c j , e j} h
    in cong₂ f (p i j (cong fst both)) (q i j (cong snd both)) })
  (small l (λ i → fst (g i))) (left l (λ i → snd (g i)))

module Exact {A B D : Group₀} (i : GroupHom A B) (d : GroupHom B D)
  (exact : (x : fst B) → isInKer d x → isInIm i x)
  (onto : isSurjective d)
  (halves : (z : fst D) → T.∥ Σ[ v ∈ fst D ] pos 2 ℤ[ D ]· v ≡ z ∥₁) where
  private
    module B = GroupStr (snd B)
    module D = GroupStr (snd D)

    abstract
      divide : (r : ℕ) (z : fst D) → T.∥ Σ[ v ∈ fst D ] pos (pow2 r) ℤ[ D ]· v ≡ z ∥₁
      divide zero z = T.∣ z , D.·IdR _ ∣₁
      divide (suc r) z = T.rec T.squash₁ (λ { (u , e) →
        T.map (λ { (v , p) → v , multiply D v 2 (pow2 r)
          ∙ cong (pos 2 ℤ[ D ]·_) p ∙ e }) (divide r u) }) (halves z)

  module At (r : ℕ) where
    n = pow2 r

    -- The choice of y is made only under truncation.
    abstract
      decompose : (x : fst B) → T.∥ Σ[ a ∈ fst A ] Σ[ y ∈ fst B ]
        fst i a B.· (pos n ℤ[ B ]· y) ≡ x ∥₁
      decompose x = T.rec T.squash₁ (λ { (v , p) →
        T.rec T.squash₁ (λ { (y , q) → finish y
          (homPresℤ· d y (pos n) ∙ cong (pos n ℤ[ D ]·_) q ∙ p) }) (onto v) })
        (divide r (fst d x))
        where
        finish : (y : fst B) → fst d (pos n ℤ[ B ]· y) ≡ fst d x →
          T.∥ Σ[ a ∈ fst A ] Σ[ w ∈ fst B ] fst i a B.· (pos n ℤ[ B ]· w) ≡ x ∥₁
        finish y p = T.map (λ { (a , q) → a , y , cong (B._· z) q
          ∙ sym (B.·Assoc x (B.inv z) z) ∙ cong (x B.·_) (B.·InvL z) ∙ B.·IdR _ })
          (exact (x B.· B.inv z) (pres· (snd d) x _ ∙ cong (fst d x D.·_)
            (presinv (snd d) z ∙ cong D.inv p) ∙ D.·InvR _))
          where
          z : fst B
          z = pos n ℤ[ B ]· y

    module Read {G : Group₀} (comm : Comm G) (h : GroupHom B G) where
      private
        module G = GroupStr (snd G)
        scale = Torsion.scale G comm n

      lower : fst A → fst G
      lower a = pos (suc n) ℤ[ G ]· fst h (fst i a)
      upper : fst B → fst G
      upper b = pos n ℤ[ G ]· fst h b

      -- Recombine using x + n y = (n+1)x + n(y-x).
      abstract
        recombine : (a : fst A) (y : fst B) →
          lower a G.· upper (B.inv (fst i a) B.· y) ≡ fst h (fst i a B.· (pos n ℤ[ B ]· y))
        recombine a y = cong (lower a G.·_)
          (cong (fst scale) (pres· (snd h) _ _ ∙ cong (G._· fst h y) (presinv (snd h) _))
          ∙ pres· (snd scale) _ _ ∙ cong (G._· upper y) (presinv (snd scale) x))
          ∙ sym (G.·Assoc x z _) ∙ cong (x G.·_)
            (G.·Assoc z (G.inv z) _ ∙ cong (G._· upper y) (G.·InvR z) ∙ G.·IdL _
            ∙ sym (homPresℤ· h y (pos n)))
          ∙ sym (pres· (snd h) _ _)
          where
          x z : fst G
          x = fst h (fst i a)
          z = fst scale x

        bound : {k l : ℕ} → ImageBound k lower → ImageBound l upper →
          ImageBound (k * l) (fst h)
        bound lo hi = image-via {C = fst A × fst B} (fst h) (λ (a , b) → lower a G.· upper b)
          (λ x → T.map (λ { (a , y , p) → (a , B.inv (fst i a) B.· y) ,
            recombine a y ∙ cong (fst h) p }) (decompose x))
          (join lower upper G._·_ lo hi)
