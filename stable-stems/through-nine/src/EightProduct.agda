{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightProduct where

-- The kernel at S⁸ and the corrected double suspension S⁷ → S⁹.

module Kernel where
  -- The kernel of π₁₆(S⁸) → π₁₇(S⁹) is the image of π₁₆(S¹⁵) under
  -- the attaching map of J₂(S⁸). The suspension of σ′η₁₄ shows that
  -- this image has exactly two elements.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using
    (makeIsGroupHom; BijectionIsoToGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import StableStems.ClassicalLow using (first; first-at-one)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.FiniteFamilyBound using (Bound; surjection-bound)
  import StemSeven.OddKernel as Rim
  open import EightDescent using (A₈; E₇; E₈; η₁₅; coordinate; retract)
  import SevenDescent as Seven
  import JamesExact

  module J = JamesExact.On 6
  attaching = π'∘∙Hom 15 J.attach

  private
    module K = Rim.Step 6 14
    module M = J.M
    module R = M.InDegree 15
    module C = Chart 1 (π'Gr 15 (S₊∙ 15)) (first 12)

    forget : M.Q.fib →∙ S₊∙ 8
    forget = fst , refl

    abstract
      agrees : (a : π' 16 (S₊∙ 15)) → fst K.column a ≡ fst attaching a
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (sym (∘∙-assoc forget M.rim u) ∙ cong (_∘∙ u) rim)
        where
        rim : forget ∘∙ M.rim ≡ J.attach
        rim = ΣPathP (refl , sym (rUnit refl))

  abstract
    preimage : (x : fst A₈) → isInKer E₈ x → isInIm attaching x
    preimage x p = PT.map (λ { (a , e) → a , sym (agrees a) ∙ e })
      (K.trace (6 , refl) (5 , refl) x p)

    killed : (a : π' 16 (S₊∙ 15)) → isInKer E₈ (fst attaching a)
    killed a = cong (fst E₈) (sym (agrees a)) ∙ sym (R.realize-bottom (fst K.column a))
      ∙ cong (fst R.realize) (M.Q.Im-fib→A⊂Ker-A→B 15 (fst K.column a)
        PT.∣ fst (π'∘∙Hom 15 M.rim) a , refl ∣₁)
      ∙ IsGroupHom.pres1 (snd R.realize)

  private
    image : GroupHom (π'Gr 15 (S₊∙ 15)) (kerGroup E₈)
    fst image a = fst attaching a , killed a
    snd image = makeIsGroupHom λ a b → kerGroup≡ E₈ (IsGroupHom.pres· (snd attaching) a b)

    abstract
      onto : isSurjective image
      onto (x , p) = PT.map (λ { (a , h) → a , kerGroup≡ E₈ h }) (preimage x p)

  abstract
    bound : Bound 2 (Ker E₈)
    bound = surjection-bound (fst image) onto C.bound

  -- The octonionic splitting identifies E₇ as a split injection.
  extra : fst A₈
  extra = fst E₇ Seven.extra

  abstract
    extra-nonzero : ¬ (extra ≡ 1π' 16)
    extra-nonzero z = Seven.extra-nonzero (sym (retract Seven.extra)
      ∙ cong coordinate (z ∙ sym (IsGroupHom.pres1 (snd E₇))) ∙ retract (1π' 15))

    extra-killed : isInKer E₈ extra
    extra-killed = Seven.extra-killed

  private
    module Binary {G : Group₀} (x : fst G) (nz : ¬ (x ≡ GroupStr.1g (snd G)))
      (f : GroupHom (ℤGroup/ 2) G) (surj : isSurjective f) where
      open GroupStr (snd G)
      abstract
        one : fst f (1 , tt) ≡ x
        one = PT.rec (is-set _ _) (λ { (i , p) → choose i p }) (surj x)
          where
          choose : (i : fst (ℤGroup/ 2)) → fst f i ≡ x → fst f (1 , tt) ≡ x
          choose = ℤ/2-elim {A = λ i → fst f i ≡ x → fst f (1 , tt) ≡ x}
            (λ p → Empty.rec (nz (sym p ∙ IsGroupHom.pres1 (snd f)))) (λ p → p)

        mono : isInjective f
        mono = ℤ/2-elim {A = λ i → isInKer f i → i ≡ (0 , tt)}
          (λ _ → refl) (λ p → Empty.rec (nz (sym one ∙ p)))

      equiv : GroupEquiv (ℤGroup/ 2) G
      equiv = BijectionIsoToGroupEquiv record { fun = f ; inj = mono ; surj = surj }

    send = compGroupHom (GroupEquiv→GroupHom (first 12)) image

    abstract
      covers : isSurjective send
      covers x = PT.map (λ { (a , h) → invEq (fst (first 12)) a ,
        cong (fst image) (secEq (fst (first 12)) a) ∙ h }) (onto x)

    module Mark = Binary {G = kerGroup E₈} (extra , extra-killed)
      (λ p → extra-nonzero (cong fst p)) send covers

  chart : GroupEquiv (ℤGroup/ 2) (kerGroup E₈)
  chart = Mark.equiv

  abstract
    at-one : fst (fst (fst chart) (1 , tt)) ≡ extra
    at-one = cong fst Mark.one

    attaching-eta : fst attaching ∣ η₁₅ ∣₂ ≡ extra
    attaching-eta = cong (fst attaching) (sym (first-at-one 12)) ∙ at-one

-- The two homomorphisms π₁₅(S⁷) → π₁₆(S⁸) → π₁₇(S⁹) lose precisely
-- the σ′η₁₄ coordinate. Insert it on the σ₈η₁₅ axis before applying
-- the second suspension. The resulting map is an isomorphism.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import SplitKernel using (C₂)
open import EightDescent using (A₇; A₈; A₉; E₈; ση₈; onto)
import SevenDescent as Seven
module K = Kernel
module Split = EightDescent.Product

private
  module C = GroupStr (snd C₂)
  open IsGroupHom
  one : fst C₂
  one = 1 , tt

  -- A character nonzero on the kernel generator cuts out a
  -- complementary subgroup, expressed here as its graph in A × C₂.
  module Graph {A G H : Group₀} (d : GroupHom A C₂)
    (e : GroupEquiv (DirProd A C₂) G)
    (p : GroupHom G H) (surj : isSurjective p)
    (k : GroupEquiv C₂ (kerGroup p)) (u : fst A)
    (du : fst d u ≡ one)
    (mark : fst (fst e) (u , C.1g) ≡ fst (fst (fst k) one)) where
    module A = GroupStr (snd A)
    module B = GroupStr (snd G)
    module D = GroupStr (snd H)
    f = fst (fst e)
    proj = compGroupHom (GroupEquiv→GroupHom e) p

    graph : GroupHom A (DirProd A C₂)
    fst graph x = x , fst d x
    snd graph = makeIsGroupHom λ x y → ≡-× refl (pres· (snd d) x y)
    hom = compGroupHom graph proj

    private
      abstract
        null : isInKer proj (u , C.1g)
        null = cong (fst p) mark ∙ snd (fst (fst k) one)

        -- Add u exactly when the two binary coordinates differ.
        adjust : (b : fst C₂) → Σ[ y ∈ fst A ] (fst d y ≡ b) × isInKer proj (y , C.1g)
        adjust = ℤ/2-elim {A = λ b → Σ[ y ∈ fst A ] (fst d y ≡ b) × isInKer proj (y , C.1g)}
          (A.1g , pres1 (snd d) , pres1 (snd proj)) (u , du , null)

        lift-pair : (x : fst A) (b : fst C₂) → isInIm hom (fst proj (x , b))
        lift-pair x b = let y , r , z = adjust (C.inv (fst d x) C.· b) in
          PT.∣ x A.· y ,
            cong (fst proj) (≡-× refl (pres· (snd d) x y ∙ cong (fst d x C.·_) r
              ∙ C.·Assoc _ _ _ ∙ cong (C._· b) (C.·InvR _) ∙ C.·IdL b
              ∙ sym (C.·IdR b)))
            ∙ pres· (snd proj) (x , b) (y , C.1g)
            ∙ cong (fst proj (x , b) D.·_) z ∙ D.·IdR _ ∣₁

        covers : isSurjective hom
        covers z = PT.rec PT.squash₁ (λ { (v , q) →
          let x , b = invEq (fst e) v in
          PT.map (λ { (a , h) → a , h ∙ cong (fst p) (secEq (fst e) v) ∙ q })
            (lift-pair x b) }) (surj z)

        mono : isInjective hom
        mono x z = choose (invEq (fst k) (f (fst graph x) , z))
          (sym (cong fst (secEq (fst k) (f (fst graph x) , z))))
          where
          match : (y : fst A) → f (fst graph x) ≡ f (y , C.1g) → fst graph x ≡ (y , C.1g)
          match y q = sym (retEq (fst e) (fst graph x)) ∙ cong (invEq (fst e)) q
            ∙ retEq (fst e) (y , C.1g)
          impossible : fst graph x ≡ (u , C.1g) → x ≡ A.1g
          impossible q = Empty.rec (fzero≠fone {k = 0}
            (sym (cong snd q) ∙ cong (fst d) (cong fst q) ∙ du))
          choose : (i : fst C₂) → f (fst graph x) ≡ fst (fst (fst k) i) → x ≡ A.1g
          choose = ℤ/2-elim {A = λ i → f (fst graph x) ≡ fst (fst (fst k) i) → x ≡ A.1g}
            (λ q → cong fst (match A.1g (q ∙ cong fst (pres1 (snd k)) ∙ sym (pres1 (snd e)))))
            (λ q → impossible (match u (q ∙ sym mark)))

    equivalence : GroupEquiv A H
    equivalence = BijectionIsoToGroupEquiv record { fun = hom ; inj = mono ; surj = covers }

    abstract
      value : fst (fst equivalence) u ≡ fst proj (A.1g , one)
      value = cong (fst proj) (≡-× (sym (A.·IdR u)) (du ∙ sym (C.·IdL one)))
        ∙ pres· (snd proj) (u , C.1g) (A.1g , one)
        ∙ cong (D._· fst proj (A.1g , one)) null ∙ D.·IdL _

  module E = Graph Seven.detect Split.equivalence E₈ onto K.chart Seven.extra
    Seven.detect-extra (Split.first-axis Seven.extra ∙ sym K.at-one)

equivalence : GroupEquiv A₇ A₉
equivalence = E.equivalence

abstract
  on-extra : fst (fst equivalence) Seven.extra ≡ fst E₈ ση₈
  on-extra = E.value ∙ cong (fst E₈) Split.second-axis
