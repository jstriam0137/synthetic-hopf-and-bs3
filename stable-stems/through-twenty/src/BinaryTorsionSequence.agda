{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryTorsionSequence where

-- Passing an exact sequence to two-torsion is exact on the right
-- when the source has exponent twice an odd integer.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; inverse; module Torsion; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import BinaryKernelLine using (B; K; module Exact)
open import PrimeTransfer using (Reduced)
open IsGroupHom

C₃ = ℤGroup/ 3
Pair = DirProd B C₃
Triple = DirProd (DirProd C₃ B) B

module Odd (m : ℕ) (u : Inverse 2 m) {G : Group₀} (comm : Comm G)
  (exponent : (x : fst G) → Period (2 · m) G x) where
  module X = Torsion G comm 2

  abstract
    reduced : Reduced 2 G
    reduced x p = sym (snd u G y p) ∙ cong (pos (fst u) ℤ[ G ]·_)
      (sym (homPresℤ· X.scale x (pos m)) ∙ sym (multiply G x 2 m) ∙ exponent x)
      ∙ rUnitℤ· G (pos (fst u))
      where
      y : fst G
      y = fst X.scale x

  module Map {A : Group₀} (ca : Comm A) (f : GroupHom G A) where
    module Y = Torsion A ca 2
    module R = At comm ca f 2
    open R public using (restriction)
    abstract
      correct : (v : fst Y.group) → isInIm f (fst v) → isInIm restriction v
      correct (y , p) = T.map (λ { (z , r) → (pos (fst u) ℤ[ G ]· (pos m ℤ[ G ]· z) ,
        homPresℤ· X.scale (pos m ℤ[ G ]· z) (pos (fst u)) ∙ cong (pos (fst u) ℤ[ G ]·_)
          (sym (multiply G z 2 m) ∙ exponent z) ∙ rUnitℤ· G (pos (fst u))) ,
        kerGroup≡ Y.scale (homPresℤ· f _ (pos (fst u)) ∙ cong (pos (fst u) ℤ[ A ]·_)
          (homPresℤ· f z (pos m) ∙ cong (pos m ℤ[ A ]·_) r) ∙ snd u A y p) })

module Short {G A W : Group₀} (cg : Comm G) (ca : Comm A) (cw : Comm W)
  (h : GroupHom G A) (d : GroupHom A W)
  (m n : ℕ) (u : Inverse 2 m) (v : Inverse 2 n)
  (eg : (x : fst G) → Period (2 · m) G x)
  (ea : (y : fst A) → Period (2 · n) A y) where
  module X = Torsion G cg 2
  module Y = Torsion A ca 2
  module Z = Torsion W cw 2
  private module H = Odd.Map m u cg eg ca h
  module D = Odd.Map n v ca ea cw d

  module With (inj : (x : fst G) → isInKer h x → Period 2 G x → x ≡ GroupStr.1g (snd G))
    (zero : (x : fst G) → isInKer d (fst h x))
    (lift : (y : fst A) → isInKer d y → isInIm h y)
    (onto : (z : fst Z.group) → isInIm d (fst z))
    (k : GroupEquiv K Y.group) (w : GroupEquiv B Z.group) where
    private
      module L = Exact H.restriction D.restriction
        (λ x p → kerGroup≡ X.scale (inj (fst x) (cong fst p) (snd x)))
        (λ x → kerGroup≡ Z.scale (zero (fst x)))
        (λ y p → H.correct y (lift (fst y) (cong fst p)))
        (λ z → D.correct z (onto z)) k w
    chart : GroupEquiv B X.group
    chart = L.chart

-- Read the binary factor in a chart by setting its odd entry to zero.
module Slice {S P A : Group₀} (ca : Comm A) (e : GroupEquiv P A)
  (f : GroupHom S P) (mono : isInjective f)
  (two : (i : fst S) → Period 2 P (fst f i))
  (all : (y : fst P) → Period 2 P y → isInIm f y) where
  private module Q = Torsion A ca 2
  private
    h = compGroupHom f (GroupEquiv→GroupHom e)
    g = GroupEquiv→GroupHom (invGroupEquiv e)
    p : GroupHom S Q.group
    fst p i = fst h i , send {n = 2} (GroupEquiv→GroupHom e) (fst f i) (two i)
    snd p = makeIsGroupHom λ i j → kerGroup≡ Q.scale (pres· (snd h) i j)
    cancel : isInjective p
    cancel i r = mono i (sym (retEq (fst e) (fst f i))
      ∙ cong (fst g) (cong fst r ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _)
    cover : isSurjective p
    cover (x , t) = T.map (λ { (i , r) → i , kerGroup≡ Q.scale
      (cong (fst (fst e)) r ∙ secEq (fst e) x) }) (all (fst g x) (send {n = 2} g x t))
  chart : GroupEquiv S Q.group
  chart = BijectionIsoToGroupEquiv (bijIso p cancel cover)

private
  two : (x : fst B) → Period 2 B x
  two = ℤ/2-elim {A = Period 2 B} refl refl
  three : (x : fst C₃) → Period 3 C₃ x
  three = Chart.period 2 C₃ idGroupEquiv
  cancel : (x : fst C₃) → Period 2 C₃ x → x ≡ fzero
  cancel x r = sym (snd (inverse 3 2 2 1 refl) C₃ x (three x))
    ∙ cong (pos 2 ℤ[ C₃ ]·_) r ∙ rUnitℤ· C₃ (pos 2)

module One {A : Group₀} (ca : Comm A) (e : GroupEquiv Pair A) where
  private
    j : GroupHom B Pair
    j = (λ x → x , fzero) , makeIsGroupHom (λ _ _ → refl)
    module V = Slice ca e j (λ x p → cong fst p) (λ x → ≡-× (two x) refl)
      (λ { (i , k) r → T.∣ i , ≡-× refl (sym (cancel k (cong snd r))) ∣₁ })
  open V public using (chart)
  abstract
    six : (x : fst A) → Period 6 A x
    six x = cong (pos 6 ℤ[ A ]·_) (sym (secEq (fst e) x)) ∙ send {n = 6}
      (GroupEquiv→GroupHom e) (invEq (fst e) x) (both (invEq (fst e) x))
      where
      both : (z : fst Pair) → Period 6 Pair z
      both (i , k) = ≡-× (multiply B i 3 2 ∙ cong (pos 3 ℤ[ B ]·_) (two i) ∙ rUnitℤ· B (pos 3))
        (multiply C₃ k 2 3 ∙ cong (pos 2 ℤ[ C₃ ]·_) (three k) ∙ rUnitℤ· C₃ (pos 2))

    reduced : Reduced 2 A
    reduced = Odd.reduced 3 (inverse 2 3 1 1 refl) ca six

module Two {A : Group₀} (ca : Comm A) (e : GroupEquiv Triple A) where
  private
    j : GroupHom K Triple
    j = (λ { (i , k) → (fzero , i) , k }) , makeIsGroupHom (λ _ _ → refl)
    module V = Slice ca e j (λ x p → ≡-× (cong (λ a → snd (fst a)) p) (cong snd p))
      (λ { (i , k) → ≡-× (≡-× refl (two i)) (two k) })
      (λ { ((i , k) , l) r → T.∣ (k , l) , ≡-× (≡-× (sym (cancel i (cong (λ a → fst (fst a)) r))) refl) refl ∣₁ })
  open V public using (chart)
