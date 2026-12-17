{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicKernel where

-- Turn an exact sequence with a cyclic first term into a description
-- of the kernel by one marked element, and descend finite-family bounds.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; isSurjective; isMono; isInIm; isInKer; IsGroupHom)
open import StemThree.CyclicPower using (module Generated)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim; ℤ/2-rec)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; Labels; pair-label; pair-label-injective; ImageBound; image-surjection; image-postcompose; precompose-surjection; image-via)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import StemThree.GroupImageBound using (kernel-read)
open import StemThree.CyclicCoordinateBound using (coordinate-bound)
open import StemThree.BoundTransfers using (image-precompose)
open import FiniteStem using (module Cancel)

-- No decidable equality on the two factors is required.
product : {m n : ℕ} {X Y : Type₀} → Bound m X → Bound n Y → Bound (m * n) (X × Y)
product {m} {n} a b l f = T.rec T.squash₁
  (λ x → T.map (join x) (b l (λ i → snd (f i)))) (a l (λ i → fst (f i)))
  where
  join : Labels m (λ i → fst (f i)) → Labels n (λ i → snd (f i)) → Labels (m * n) f
  join (u , p) (v , q) = (λ i → pair-label (u i , v i)) , λ i j h →
    let both = pair-label-injective {a = u i , v i} {b = u j , v j} h
    in ≡-× (p i j (cong fst both)) (q i j (cong snd both))

module Column {D A B : Group₀} (d : ℕ) (chart : GroupEquiv (ℤGroup/ suc d) D)
  (f : GroupHom D A) (E : GroupHom A B)
  (exact : (x : fst A) → isInKer E x ≡ isInIm f x) where
  module C = Chart d D chart
  private module G = GroupStr (snd A)
  u = fst f C.generator

  Spanned : fst A → Type₀
  Spanned x = T.∥ Σ[ i ∈ Fin (suc d) ] pos (fst i) ℤ[ A ]· u ≡ x ∥₁

  abstract
    killed : (a : fst D) → isInKer E (fst f a)
    killed a = transport (sym (exact _)) T.∣ a , refl ∣₁

    period : pos (suc d) ℤ[ A ]· u ≡ G.1g
    period = sym (homPresℤ· f C.generator (pos (suc d)))
      ∙ cong (fst f) (C.period C.generator) ∙ IsGroupHom.pres1 (snd f)

    kernel : (x : fst A) → isInKer E x ≡ Spanned x
    kernel x = exact x ∙ hPropExt T.squash₁ T.squash₁
      (T.map λ { (a , p) → invEq (fst chart) a ,
        sym (homPresℤ· f C.generator _) ∙ cong (fst f) (C.generates a) ∙ p })
      (T.map λ { (i , p) → (pos (fst i) ℤ[ D ]· C.generator) ,
        homPresℤ· f C.generator (pos (fst i)) ∙ p })

  open Generated A u d period public using (hom)

  abstract
    divide : isSurjective E → isMono hom → (k : ℕ) → Bound (k * suc d) (fst A) → Bound k (fst B)
    divide onto mono k = Cancel.cancel k d E onto (fst hom)
      (λ _ _ p → mono p) (λ i → transport (sym (kernel _)) T.∣ i , refl ∣₁)

-- A nonzero kernel element is enough to cancel a factor of two,
-- independently of its order and of the exact size of the kernel.
abstract
  halve : {A B : Group₀} (E : GroupHom A B) → isSurjective E →
    (x : fst A) → isInKer E x → ¬ (x ≡ GroupStr.1g (snd A)) →
    (k : ℕ) → Bound (k * 2) (fst A) → Bound k (fst B)
  halve {A} E onto x killed nz k = Cancel.cancel k 1 E onto w distinct
    (ℤ/2-elim {A = λ i → isInKer E (w i)} (IsGroupHom.pres1 (snd E)) killed)
    where
    w : Fin 2 → fst A
    w = ℤ/2-elim {A = λ _ → fst A} (GroupStr.1g (snd A)) x

    distinct : (i j : Fin 2) → w i ≡ w j → i ≡ j
    distinct = ℤ/2-elim {A = λ i → (j : Fin 2) → w i ≡ w j → i ≡ j}
      (ℤ/2-elim {A = λ j → w (0 , tt) ≡ w j → (0 , tt) ≡ j} (λ _ → refl) (λ p → Empty.rec (nz (sym p))))
      (ℤ/2-elim {A = λ j → w (1 , tt) ≡ w j → (1 , tt) ≡ j} (λ p → Empty.rec (nz p)) (λ _ → refl))

-- Suppose the source splits as a cyclic factor and D. A single
-- relation whose first coordinate is n bounds the image by n times
-- the size of the image of D, even when D itself is unknown.
module Relation {U D G : Group₀} (x : fst U)
  (generates : (u : fst U) → Σ[ k ∈ ℤ ] k ℤ[ U ]· x ≡ u)
  (h : GroupHom (DirProd U D) G) where
  private
    module A = GroupStr (snd U)
    source = DirProd ℤGroup D

    number : GroupHom source ℤGroup
    number = fst , makeIsGroupHom (λ _ _ → refl)

    raise : GroupHom source (DirProd U D)
    fst raise (k , y) = (k ℤ[ U ]· x) , y
    snd raise = makeIsGroupHom (λ a b → ≡-× (distrℤ· U x (fst a) (fst b)) refl)
    output = compGroupHom raise h

    abstract
      covers : isSurjective raise
      covers (u , y) = T.∣ (fst (generates u) , y) , ≡-× (snd (generates u)) refl ∣₁

  tail : fst D → fst G
  tail y = fst h (A.1g , y)

  abstract
    image : (d : ℕ) (y : fst D) → isInKer h ((pos (suc d) ℤ[ U ]· x) , y) →
      (k : ℕ) → ImageBound k tail → ImageBound (suc d * k) (fst h)
    image d y kill k small = precompose-surjection (fst h) (fst raise) covers
      (coordinate-bound output number d (pos (suc d) , y) refl kill
        (image-via (kernel-read output number) tail
          (λ { ((z , t) , p) → T.∣ t , cong (λ w → fst output (w , t)) (sym p) ∣₁ }) small))

    bound : isSurjective h → (d : ℕ) (y : fst D) → isInKer h ((pos (suc d) ℤ[ U ]· x) , y) →
      (k : ℕ) → ImageBound k tail → Bound (suc d * k) (fst G)
    bound onto d y kill k small = image-surjection (fst h) onto (image d y kill k small)

-- An element outside the image gives two disjoint translates. When
-- those translates cover, the decomposition is an equivalence of sets.
-- It need not respect the direct product group law.
module TwoCosets {D G : Group₀} (f : GroupHom D G) (a : fst G) where
  private
    open IsGroupHom
    module A = GroupStr (snd D)
    module B = GroupStr (snd G)
    M = ℤGroup/ 2
    Image = imGroup f

  P = DirProd M Image
  side : Fin 2 → fst G
  side = ℤ/2-rec B.1g a

  join : fst P → fst G
  join (i , x) = side i B.· fst x

  Covered : fst G → Type₀
  Covered y = T.∥ Σ[ x ∈ fst P ] join x ≡ y ∥₁

  private
    incl : fst D → fst Image
    incl d = fst f d , T.∣ d , refl ∣₁

    abstract
      apart : (x y : fst Image) → join (fzero , x) ≡ join (fone , y) → isInIm f a
      apart x y eq = T.map2 (λ { (v , p) (w , q) → (v A.· A.inv w) ,
        pres· (snd f) v _ ∙ cong₂ B._·_ p (presinv (snd f) w ∙ cong B.inv q)
        ∙ cong (B._· B.inv (fst y)) (sym (B.·IdL _) ∙ eq)
        ∙ sym (B.·Assoc a _ _) ∙ cong (a B.·_) (B.·InvR _) ∙ B.·IdR _ }) (snd x) (snd y)

      separate : ¬ isInIm f a → (x y : fst Image) (i j : Fin 2) →
        join (i , x) ≡ join (j , y) → i ≡ j
      separate no x y = ℤ/2-elim {A = λ i → (j : Fin 2) → join (i , x) ≡ join (j , y) → i ≡ j}
        (ℤ/2-elim {A = λ j → join (fzero , x) ≡ join (j , y) → fzero ≡ j}
          (λ _ → refl) (λ p → Empty.rec (no (apart x y p))))
        (ℤ/2-elim {A = λ j → join (fone , x) ≡ join (j , y) → fone ≡ j}
          (λ p → Empty.rec (no (apart y x (sym p)))) (λ _ → refl))

      mono : ¬ isInIm f a → {u v : fst P} → join u ≡ join v → u ≡ v
      mono no {i , x} {j , y} p = ≡-× eq
        (Σ≡Prop (λ _ → T.squash₁) (GroupTheory.·CancelL G (side i)
          (p ∙ cong (λ z → join (z , y)) (sym eq))))
        where
        eq : i ≡ j
        eq = separate no x y i j p

  abstract
    shift : (x : fst G) → Covered x → (d : fst D) → Covered (x B.· fst f d)
    shift x c d = T.map (λ { ((i , y) , p) →
      (i , GroupStr._·_ (snd Image) y (incl d)) ,
      B.·Assoc _ _ _ ∙ cong (B._· fst f d) p }) c

    powers : (d : fst D) → pos 2 ℤ[ G ]· a ≡ fst f d → (n : ℕ) → Covered (pos n ℤ[ G ]· a)
    powers d p 0 = T.∣ (fzero , GroupStr.1g (snd Image)) , B.·IdR _ ∣₁
    powers d p 1 = T.∣ (fone , GroupStr.1g (snd Image)) , refl ∣₁
    powers d p (suc (suc n)) = subst Covered
      (cong ((pos n ℤ[ G ]· a) B.·_) (sym p) ∙ sym (distrℤ· G a (pos n) (pos 2)))
      (shift _ (powers d p n) d)

  chart : ¬ isInIm f a → isSurjection join → fst P ≃ fst G
  chart no covers = join , isEmbedding×isSurjection→isEquiv (injEmbedding B.is-set (mono no) , covers)

  -- The converse bound only needs disjointness.
  abstract
    cancel : ¬ isInIm f a → (m : ℕ) → Bound (m * 2) (fst G) → ImageBound m (fst f)
    cancel no m small = image-precompose (λ (x : fst Image) → fst x) incl
      (image-postcompose (λ (x : fst Image) → x) fst
        (Cancel.cancel m 1 projection (λ x → T.∣ (fzero , x) , refl ∣₁)
          (λ i → i , GroupStr.1g (snd Image)) (λ _ _ p → cong fst p) (λ _ → refl)
          (λ n g → T.map (λ { (c , p) → c , λ i j r → mono no {g i} {g j} (p i j r) })
            (small n (λ i → join (g i))))))
      where
      projection : GroupHom P Image
      projection = snd , makeIsGroupHom (λ _ _ → refl)
