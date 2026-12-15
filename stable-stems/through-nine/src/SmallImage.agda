{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SmallImage where

-- A four-label cover modulo the image of f forces that image to meet
-- every embedded cube nontrivially. If the source has at most two
-- elements the preimage and its cube coordinate are both unique.
open import Cubical.Foundations.Prelude hiding (Cube; Lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; equivEq; invEq; retEq; secEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Fin.Base using (Fin; fzero; any?)
open import Cubical.Data.Fin.Properties using (pigeonhole; discreteFin)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; isProp¬; yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom; GroupEquiv≡)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import StemThree.FiniteFamilyBound using
  (Bound; ImageBound; Labels; finite-choice; image-surjection; pair-label; pair-label-injective;
   isPropImageBound)
open import StemThree.BoundExhaustion using (exhausts)
import TwoClassGroup
open import SplitKernel using (C₂; Cube; code)

private
  module C = GroupStr (snd Cube)
  open IsGroupHom

  module Two (A : Group₀) (small : Bound 2 (fst A)) (a : fst A)
    (nonzero : ¬ (a ≡ GroupStr.1g (snd A))) where
    open GroupStr (snd A)

    private
      pair : Fin 2 → fst A
      pair (0 , tt) = 1g
      pair (1 , tt) = a
      pair (suc (suc _) , p) = Empty.rec p

      faithful : {i j : Fin 2} → pair i ≡ pair j → i ≡ j
      faithful {0 , tt} {0 , tt} _ = refl
      faithful {0 , tt} {1 , tt} p = Empty.rec (nonzero (sym p))
      faithful {1 , tt} {0 , tt} p = Empty.rec (nonzero p)
      faithful {1 , tt} {1 , tt} _ = refl
      faithful {suc (suc _) , p} _ = Empty.rec p
      faithful {_} {suc (suc _) , p} _ = Empty.rec p

    cases : (x : fst A) → PT.∥ (x ≡ 1g) ⊎ (x ≡ a) ∥₁
    cases x = PT.map (λ { ((0 , tt) , p) → inl (sym p)
                        ; ((1 , tt) , p) → inr (sym p)
                        ; ((suc (suc _) , q) , _) → Empty.rec q })
      (exhausts small pair faithful x)

    module Cyclic = TwoClassGroup.At A a nonzero cases

-- For each occupied label in the finite family, choose a reference
-- member. Record the image of the difference from that reference by
-- one more bit. This does not require decidable equality on G.
module Cover {A G : Group₀} (f : GroupHom A G)
  {V : Type₀} (map : V → fst G)
  (onto : (t : fst G) → PT.∥ Σ[ v ∈ V ] (map v ≡ t) ∥₁)
  (char : V → Fin 4)
  (realization : (x y : V) → char x ≡ char y →
    isInIm f (GroupStr._·_ (snd G) (map x) (GroupStr.inv (snd G) (map y)))) where
  private
    open GroupStr (snd G)
    module Family {n} (v : Fin (suc n) → V) where
      label = char ∘ v

      index : Fin 4 → Fin (suc n)
      index a with any? (λ i → discreteFin (label i) a)
      ... | yes (i , _) = i
      ... | no _ = fzero

      occupied : (i : Fin (suc n)) → label i ≡ label (index (label i))
      occupied i with any? (λ j → discreteFin (label j) (label i))
      ... | yes (j , p) = sym p
      ... | no absent = Empty.rec (absent (i , refl))

      reference = map ∘ v ∘ index
      Lift : Fin (suc n) → Type₀
      Lift i = Σ[ a ∈ fst A ] fst f a ≡ map (v i) · inv (reference (label i))

      combine : (u : (i : Fin (suc n)) → Lift i) →
        Labels 2 (λ i → fst f (fst (u i))) → Labels 8 (map ∘ v)
      combine u (bit , controls) = (λ i → pair-label (label i , bit i)) , agree
        where
        agree : (i j : Fin (suc n)) →
          pair-label (label i , bit i) ≡ pair-label (label j , bit j) → map (v i) ≡ map (v j)
        agree i j p = GroupTheory.·CancelR G (inv (reference (label i)))
          (sym (snd (u i)) ∙ controls i j (cong snd both) ∙ snd (u j)
            ∙ cong (λ k → map (v j) · inv (reference k)) (sym (cong fst both)))
          where
          both : (label i , bit i) ≡ (label j , bit j)
          both = pair-label-injective p

      bound-family : ImageBound 2 (fst f) → PT.∥ Labels 8 (map ∘ v) ∥₁
      bound-family small = PT.rec PT.squash₁
        (λ u → PT.map (combine u) (small (suc n) (λ i → fst (u i))))
        (finite-choice {P = Lift} (λ i → realization (v i) (v (index (label i))) (occupied i)))

    labels : ImageBound 2 (fst f) → ImageBound 8 map
    labels small zero v = PT.∣ (λ ()) , (λ ()) ∣₁
    labels small (suc n) v = Family.bound-family v small

  abstract
    bound : ImageBound 2 (fst f) → Bound 8 (fst G)
    bound small = image-surjection map onto (labels small)

module On {A G : Group₀} (f : GroupHom A G)
  {V : Type₀} (map : V → fst G)
  (onto : (t : fst G) → PT.∥ Σ[ v ∈ V ] (map v ≡ t) ∥₁)
  (char : V → Fin 4)
  (realization : (x y : V) → char x ≡ char y →
    isInIm f (GroupStr._·_ (snd G) (map x) (GroupStr.inv (snd G) (map y))))
  (hom : GroupHom Cube G) (mono : isMono hom) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd G)

  Witness : Type₀
  Witness = Σ[ a ∈ fst A ] Σ[ i ∈ fst Cube ] (fst f a ≡ fst hom i) × (¬ (i ≡ C.1g))

  private
    index = Iso.inv code
    Family = (k : Fin 8) → Σ[ v ∈ V ] (map v ≡ fst hom (index k))

    abstract
      different : (i j : Fin 8) → ¬ (i ≡ j) → ¬ (index i C.· C.inv (index j) ≡ C.1g)
      different i j ne p = ne (sym (Iso.sec code i)
        ∙ cong (Iso.fun code) (GroupTheory.·CancelR Cube (C.inv (index j))
          (p ∙ sym (C.·InvR (index j)))) ∙ Iso.sec code j)

      collide : (v : Family) (i j : Fin 8) → ¬ (i ≡ j) →
        char (fst (v i)) ≡ char (fst (v j)) → PT.∥ Witness ∥₁
      collide v i j ne p = PT.map (λ { (a , q) →
        a , index i C.· C.inv (index j) ,
        q ∙ cong₂ Y._·_ (snd (v i)) (cong Y.inv (snd (v j)) ∙ sym (presinv (snd hom) (index j)))
          ∙ sym (pres· (snd hom) (index i) (C.inv (index j))) ,
        different i j ne }) (realization (fst (v i)) (fst (v j)) p)

      choose : Family → PT.∥ Witness ∥₁
      choose v = let i , j , ne , p = pigeonhole {m = 4} {n = 8} (3 , refl) (λ k → char (fst (v k)))
                 in collide v i j ne p

  abstract
    intersection : PT.∥ Witness ∥₁
    intersection = PT.rec PT.squash₁ choose (finite-choice (λ k → onto (fst hom (index k))))

    nonzero : (w : Witness) → ¬ (fst f (fst w) ≡ Y.1g)
    nonzero (a , i , p , ne) z = ne (mono {i} {C.1g} (sym p ∙ z ∙ sym (pres1 (snd hom))))

    nontrivial : (w : Witness) → ¬ (fst w ≡ X.1g)
    nontrivial w z = nonzero w (cong (fst f) z ∙ pres1 (snd f))

    unique : Bound 2 (fst A) → isProp Witness
    unique small w v = Σ≡Prop only (PT.rec (X.is-set _ _)
      (λ { (inl z) → Empty.rec (nontrivial w z) ; (inr p) → p })
      (Two.cases A small (fst v) (nontrivial v) (fst w)))
      where
      only : (a : fst A) → isProp (Σ[ i ∈ fst Cube ]
        (fst f a ≡ fst hom i) × (¬ (i ≡ C.1g)))
      only a (i , p , _) (j , q , _) = Σ≡Prop (λ _ → isProp× (Y.is-set _ _) (isProp¬ _))
        (mono {i} {j} (sym p ∙ q))

    generator : Bound 2 (fst A) → Witness
    generator small = PT.rec (unique small) (λ w → w) intersection

  private
    module Size (small : Bound 2 (fst A)) = Two A small (fst (generator small))
      (nontrivial (generator small))

  abstract
    chart : Bound 2 (fst A) → GroupEquiv C₂ A
    chart small = Size.Cyclic.equivalence small

    at-one : (small : Bound 2 (fst A)) →
      fst (fst (chart small)) (1 , tt) ≡ fst (generator small)
    at-one small = Size.Cyclic.at-one small

    survives : (b : Bound 2 (fst A)) → ¬ (fst f (fst (fst (chart b)) (1 , tt)) ≡ Y.1g)
    survives b p = nonzero (generator b) (cong (fst f) (sym (at-one b)) ∙ p)

    injective : Bound 2 (fst A) → isMono f
    injective small = isInjective→isMono f λ x p → PT.rec (X.is-set _ _)
      (λ { (inl z) → z ; (inr z) → Empty.rec (nonzero (generator small) (cong (fst f) (sym z) ∙ p)) })
      (Size.cases small x)

-- Only the image needs to have at most two elements. Factor f through
-- that group before applying the uniqueness argument.
module Image {A G : Group₀} (f : GroupHom A G)
  {V : Type₀} (map : V → fst G)
  (onto : (t : fst G) → PT.∥ Σ[ v ∈ V ] (map v ≡ t) ∥₁)
  (char : V → Fin 4)
  (realization : (x y : V) → char x ≡ char y →
    isInIm f (GroupStr._·_ (snd G) (map x) (GroupStr.inv (snd G) (map y))))
  (hom : GroupHom Cube G) (mono : isMono hom) where

  group : Group₀
  group = imGroup f

  private
    module M = GroupStr (snd group)
    module Y = GroupStr (snd G)
    module B = GroupStr (snd C₂)

    entry : fst A → fst group
    entry a = fst f a , PT.∣ a , refl ∣₁

    inclusion : GroupHom group G
    fst inclusion = fst
    snd inclusion = makeIsGroupHom (λ _ _ → refl)

    lift-difference : (x y : V) → char x ≡ char y →
      isInIm inclusion (map x Y.· Y.inv (map y))
    lift-difference x y p = PT.∣ (_ , realization x y p) , refl ∣₁

    module R = On inclusion map onto char lift-difference hom mono

    small : ImageBound 2 (fst f) → Bound 2 (fst group)
    small b = image-surjection entry
      (λ { (g , p) → PT.map (λ { (a , q) → a , Σ≡Prop (λ _ → PT.squash₁) q }) p })
      (λ n v → PT.map (λ { (label , controls) →
        label , λ i j p → Σ≡Prop (λ _ → PT.squash₁) (controls i j p) }) (b n v))

    two : (x : fst C₂) → x B.· x ≡ B.1g
    two = ℤ/2-elim {A = λ x → x B.· x ≡ B.1g} refl refl

    cube-two : (i : fst Cube) → i C.· i ≡ C.1g
    cube-two (x , y , z) = ≡-× (two x) (≡-× (two y) (two z))

    order : (w : R.Witness) → fst w M.· fst w ≡ M.1g
    order (a , i , p , _) = Σ≡Prop (λ _ → PT.squash₁)
      (cong₂ Y._·_ p p ∙ sym (pres· (snd hom) i i)
        ∙ cong (fst hom) (cube-two i) ∙ pres1 (snd hom))

  -- The cube intersection supplies an involution even before the
  -- image bound is known.
  abstract
    involution : PT.∥ Σ[ a ∈ fst group ] (¬ (a ≡ M.1g)) × (a M.· a ≡ M.1g) ∥₁
    involution = PT.map (λ w → fst w , R.nontrivial w , order w) R.intersection

    generator : ImageBound 2 (fst f) → R.Witness
    generator b = R.generator (small b)

    chart : ImageBound 2 (fst f) → GroupEquiv C₂ group
    chart b = R.chart (small b)

    at-one : (b : ImageBound 2 (fst f)) →
      fst (fst (chart b)) (1 , tt) ≡ fst (generator b)
    at-one b = R.at-one (small b)

    marked : (b : ImageBound 2 (fst f)) → Σ[ i ∈ fst Cube ]
      (fst (fst (fst (chart b)) (1 , tt)) ≡ fst hom i) × (¬ (i ≡ C.1g))
    marked b = let _ , i , p , ne = generator b in i , cong fst (at-one b) ∙ p , ne

    necessary : GroupEquiv C₂ group → ImageBound 2 (fst f)
    necessary e n v = PT.∣ (λ i → invEq (fst e) (entry (v i))) , (λ i j p → cong fst
      (sym (secEq (fst e) (entry (v i))) ∙ cong (fst (fst e)) p ∙ secEq (fst e) (entry (v j)))) ∣₁

  private
    abstract
      nonzero : (e : GroupEquiv C₂ group) → ¬ (fst (fst e) (1 , tt) ≡ M.1g)
      nonzero e p = snotz (cong fst (sym (retEq (fst e) (1 , tt))
        ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd e))) ∙ retEq (fst e) B.1g))

      unique : isProp (GroupEquiv C₂ group)
      unique e d = GroupEquiv≡ (equivEq (funExt
        (ℤ/2-elim {A = λ i → fst (fst e) i ≡ fst (fst d) i}
          (pres1 (snd e) ∙ sym (pres1 (snd d)))
          (PT.rec (M.is-set _ _)
            (λ { (inl z) → Empty.rec (nonzero e z) ; (inr p) → p })
            (Two.cases group (small (necessary d)) (fst (fst d) (1 , tt))
              (nonzero d) (fst (fst e) (1 , tt)))))))

  criterion : ImageBound 2 (fst f) ≃ GroupEquiv C₂ group
  criterion = propBiimpl→Equiv (isPropImageBound _ _) unique chart necessary
