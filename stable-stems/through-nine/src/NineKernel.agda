{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineKernel where

-- The two final suspension kernels in stem nine.
-- Compare the James attachment with the Whitehead square, then
-- use torsion to see that the next suspension loses no further classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; _+_) renaming (_·_ to _·ℕ_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int using (ℤ; pos; abs; ·Comm; ·lCancel) renaming (_·_ to _*_)
open import Cubical.Data.Sigma using (ΣPathP; ≡-×)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; homPresℤ·)
open import StableStems.ClassicalLow using (first; first-at-one; module H)
open import SuspendedEtaChain using (η₃)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound; image-via)
open import HopfCoordinates using (V; eighteen-nine)
import CriticalEleven
import HopfKernel.Brunerie as Whitehead
import StemSeven.EtaPre as Pre
import StemSeven.JamesStage as Stage
import StemSeven.OddKernel as Rim

-- In the range of the first James attachment the suspension kernel
-- is exactly the image of the Whitehead square in every degree.
module James (r : ℕ) where
  module M = Stage.At r
  module W = Whitehead.Critical r
  private
    forget : M.Q.fib →∙ M.X
    forget = fst , refl

    pre = [_∣_]-pre {n = suc r} {m = suc r} (idfun∙ M.X) (idfun∙ M.X)
    fold : (x : join (S₊ (suc r)) (S₊ (suc r))) → fold⋁ (M.J₂.W x) ≡ fst pre x
    fold (inl x) = refl
    fold (inr x) = refl
    fold (push a b i) j = path j i
      where
      path : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
      path = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
        ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

    abstract
      rim : forget ∘∙ M.rim ≡ W.w
      rim = ΣPathP (funExt (fold ∘ sphere→Join (suc r) (suc r)) , refl)

  module Degree (n : ℕ) where
    module K = Rim.Step r n
    module R = M.InDegree (suc n)
    E = suspMapπ'Hom {A = M.X} (suc n)
    attaching = π'∘∙Hom (suc n) W.w

    abstract
      agrees : (a : π' (suc (suc n)) (S₊∙ M.s)) → fst K.column a ≡ fst attaching a
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (sym (∘∙-assoc forget M.rim u) ∙ cong (_∘∙ u) rim)

      killed : (a : π' (suc (suc n)) (S₊∙ M.s)) → isInKer E (fst attaching a)
      killed a = cong (fst E) (sym (agrees a)) ∙ sym (R.realize-bottom (fst K.column a))
        ∙ cong (fst R.realize) (M.Q.Im-fib→A⊂Ker-A→B (suc n) (fst K.column a)
          T.∣ fst (π'∘∙Hom (suc n) M.rim) a , refl ∣₁)
        ∙ IsGroupHom.pres1 (snd R.realize)

      preimage : suc (suc n) + 2 ≤ 3 ·ℕ M.d → suc (suc n) + 1 ≤ M.t →
        (x : π' (suc (suc n)) M.X) → isInKer E x → isInIm attaching x
      preimage a b x p = T.map (λ { (z , e) → z , sym (agrees z) ∙ e })
        (K.trace a b x p)

      exact : suc (suc n) + 2 ≤ 3 ·ℕ M.d → suc (suc n) + 1 ≤ M.t →
        (x : π' (suc (suc n)) M.X) → isInKer E x ≡ isInIm attaching x
      exact a b x = hPropExt (ST.squash₂ _ _) T.squash₁ (preimage a b x)
        (T.rec (ST.squash₂ _ _) λ { (z , p) → cong (fst E) (sym p) ∙ killed z })

-- A homomorphism with infinite cyclic kernel is injective on torsion.
module Infinite (G : Group₀) (a : fst G) where
  open GroupStr (snd G)

  abstract
    scale : (n : ℕ) (z : ℤ) →
      (pos n * z) ℤ[ G ]· a ≡ pos n ℤ[ G ]· (z ℤ[ G ]· a)
    scale zero z = refl
    scale (suc n) z = distrℤ· G a z (pos n * z) ∙ cong ((z ℤ[ G ]· a) ·_) (scale n z)

  module For {B : Group₀} (p : GroupHom G B)
    (infinite : (z : ℤ) → z ℤ[ G ]· a ≡ 1g → z ≡ pos 0)
    (kernel : (x : fst G) → isInKer p x → T.∥ Σ[ z ∈ ℤ ] z ℤ[ G ]· a ≡ x ∥₁) where

    abstract
      reflect : (k : ℕ) (x : fst G) → pos (suc k) ℤ[ G ]· x ≡ 1g → isInKer p x → x ≡ 1g
      reflect k x period q = T.rec (is-set _ _) (λ { (z , r) → sym r
        ∙ cong (_ℤ[ G ]· a) (cancel z (infinite (n * z)
          (scale (suc k) z ∙ cong (n ℤ[ G ]·_) r ∙ period))) }) (kernel x q)
        where
        n : ℤ
        n = pos (suc k)
        cancel : (z : ℤ) → n * z ≡ pos 0 → z ≡ pos 0
        cancel z e = ·lCancel n z (pos 0) (e ∙ ·Comm (pos 0) n) (λ v → snotz (cong abs v))

-- On π₁₈(S⁹) the attaching sphere contributes just 0 and [ι₉,ι₉]η₁₇.
A₉ = π'Gr 17 (S₊∙ 9)
E₉ = suspMapπ'Hom {A = S₊∙ 9} 17
E₁₀ = Whitehead.Critical.E 8
stable = compGroupHom E₉ E₁₀

module W = Whitehead.Critical 7
η₁₇ = H.suspend η₃ 14
right = Pre.With.At.by (H.suspend η₃ 13) (S₊∙ 9)
wη : fst A₉
wη = fst right W.square

representative : wη ≡ ST.∣ W.w ∘∙ η₁₇ ∣₂
representative = refl

Cases : fst A₉ → Type₀
Cases x = (x ≡ 1π' 18) ⊎ (x ≡ wη)

private
  module R = James.Degree 7 16
  module C = Chart 1 (π'Gr 17 (S₊∙ 17)) (first 14)
  open IsGroupHom
  f = fst R.attaching

  abstract
    image : (x : fst A₉) → isInKer E₉ x → isInIm R.attaching x
    image = R.preimage (7 , refl) (6 , refl)

    cases : (a : π' 18 (S₊∙ 17)) → Cases (f a)
    cases a = subst Cases (cong f (secEq (fst (first 14)) a))
      (split (invEq (fst (first 14)) a))
      where
      split : (i : fst (ℤGroup/ 2)) → Cases (f (fst (fst (first 14)) i))
      split = ℤ/2-elim {A = λ i → Cases (f (fst (fst (first 14)) i))}
        (inl (cong f (pres1 (snd (first 14))) ∙ pres1 (snd R.attaching)))
        (inr (cong f (first-at-one 14)))

abstract
  killed : isInKer E₉ wη
  killed = R.killed ST.∣ η₁₇ ∣₂

  kernel : (x : fst A₉) → isInKer E₉ x → T.∥ Cases x ∥₁
  kernel x p = T.map (λ { (a , q) → subst Cases q (cases a) }) (image x p)

  exact : (x : fst A₉) → isInKer E₉ x ≡ T.∥ Cases x ∥₁
  exact x = hPropExt (ST.squash₂ _ _) T.squash₁ (kernel x)
    (T.rec (ST.squash₂ _ _) λ { (inl p) → cong (fst E₉) p ∙ pres1 (snd E₉)
                               ; (inr p) → cong (fst E₉) p ∙ killed })

  kernel-nonzero : (wη ≡ 1π' 18 → ⊥) → (x : fst A₉) → isInKer E₉ x → Cases x
  kernel-nonzero nz x p = T.rec (isProp⊎ (ST.squash₂ _ _) (ST.squash₂ _ _)
    (λ a b → nz (sym b ∙ a))) (λ c → c) (kernel x p)

  bound-of : {B : Group₀} (p : GroupHom A₉ B) →
    ((x : fst A₉) → isInKer p x → isInKer E₉ x) → Bound 2 (fst (kerGroup p))
  bound-of p back l g = T.map (λ { (m , b) → m , λ i j z → kerGroup≡ p (b i j z) }) (labels l g)
    where
    labels : ImageBound 2 (λ (z : fst (kerGroup p)) → fst z)
    labels = image-via fst f (λ { (x , q) → image x (back x q) }) (source-bound f C.bound)

  bound : Bound 2 (fst (kerGroup E₉))
  bound = bound-of E₉ (λ _ p → p)

-- Every element of π₁₈(S⁹) has order dividing two. Its image avoids
-- all nonzero multiples of [ι₁₀,ι₁₀], the kernel generator on S¹⁰.
private
  C₂ = ℤGroup/ 2
  module A = GroupStr (snd A₉)
  module Ten = CriticalEleven.Ten
  module K = Infinite.For Ten.G Ten.square E₁₀ Ten.infinite Ten.kernel→multiple

  abstract
    bit : (x : fst C₂) → pos 2 ℤ[ C₂ ]· x ≡ GroupStr.1g (snd C₂)
    bit = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ GroupStr.1g (snd C₂)} refl refl

    four : (x : fst V) → pos 2 ℤ[ V ]· x ≡ GroupStr.1g (snd V)
    four (x , y , z , t) = ≡-× (bit x) (≡-× (bit y) (≡-× (bit z) (bit t)))

    exponent : GroupEquiv V A₉ → (x : fst A₉) → pos 2 ℤ[ A₉ ]· x ≡ A.1g
    exponent e x = cong (pos 2 ℤ[ A₉ ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
      ∙ cong (fst (fst e)) (four (invEq (fst e) x)) ∙ pres1 (snd e)

abstract
  two : (x : fst A₉) → pos 2 ℤ[ A₉ ]· x ≡ 1π' 18
  two x = T.rec (A.is-set _ _) (λ e → exponent e x) eighteen-nine

  reflect : (x : fst A₉) → isInKer stable x → isInKer E₉ x
  reflect x = K.reflect 1 (fst E₉ x)
    (sym (homPresℤ· E₉ x (pos 2)) ∙ cong (fst E₉) (two x) ∙ pres1 (snd E₉))

  stable-exact : (x : fst A₉) → isInKer stable x ≡ T.∥ Cases x ∥₁
  stable-exact x = hPropExt (GroupStr.is-set (snd Ten.GΣ) _ _) (GroupStr.is-set (snd Ten.G) _ _)
    (reflect x) (λ q → cong (fst E₁₀) q ∙ pres1 (snd E₁₀)) ∙ exact x

  stable-killed : isInKer stable wη
  stable-killed = cong (fst E₁₀) killed ∙ pres1 (snd E₁₀)

  stable-bound : Bound 2 (fst (kerGroup stable))
  stable-bound = bound-of stable reflect
