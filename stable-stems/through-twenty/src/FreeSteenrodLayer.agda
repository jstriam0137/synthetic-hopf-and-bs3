{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeSteenrodLayer where

-- The free module of operations on a finite family of mod-two
-- Eilenberg--Mac Lane factors, expressed in chain coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base

private module ProductBinaryBasis where
  -- Reduced cohomology in the stable product range has a basis
  -- obtained by pulling the individual bases back along the projections.

  open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)

  private module JoinBinaryBases where
    -- Bases for a split pair of maps. The index is allowed to be a
    -- dependent finite sum, as for products of different EM degrees.
    open import Cubical.Data.Nat using (ℕ; zero; suc)
    open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import FreeBinaryFamily using (module At)
    open IsGroupHom

    module Split (V W U : AbGroup ℓ-zero) (i : AbGroupHom V U) (j : AbGroupHom W U)
      (p : AbGroupHom U V) (q : AbGroupHom U W)
      (pi : (x : fst V) → fst p (fst i x) ≡ x)
      (qj : (x : fst W) → fst q (fst j x) ≡ x)
      (pj : (x : fst W) → fst p (fst j x) ≡ AbGroupStr.0g (snd V))
      (qi : (x : fst V) → fst q (fst i x) ≡ AbGroupStr.0g (snd W))
      (detect : (x y : fst U) → fst p x ≡ fst p y → fst q x ≡ fst q y → x ≡ y) where

      private
        module A = AbGroupStr (snd V)
        module B = AbGroupStr (snd W)
        module C = AbGroupStr (snd U)

      abstract
        decompose : (x : fst U) → fst i (fst p x) C.+ fst j (fst q x) ≡ x
        decompose x = detect _ x
          (pres· (snd p) _ _ ∙ cong₂ A._+_ (pi _) (pj _) ∙ A.+IdR _)
          (pres· (snd q) _ _ ∙ cong₂ B._+_ (qi _) (qj _) ∙ B.+IdL _)

      module Join (n : ℕ) (I : Fin (suc n) → Type)
        (a : I fzero → fst V)
        (b : (Σ[ z ∈ Fin n ] I (fsuc z)) → fst W)
        (c : (Σ[ z ∈ Fin (suc n) ] I z) → fst U)
        (left : (x : I fzero) → c (fzero , x) ≡ fst i (a x))
        (right : (z : Fin n) (x : I (fsuc z)) → c (fsuc z , x) ≡ fst j (b (z , x)))
        (ea : At.Free _ V a) (eb : At.Free _ W b) where

        generate : At.Generate _ U c
        generate Q prop z plus q₀ x = subst Q (decompose x) (plus _ _
          (fst ea (λ y → Q (fst i y)) (λ y → prop _) (subst Q (sym (pres1 (snd i))) z)
            (λ v w r s → subst Q (sym (pres· (snd i) v w)) (plus _ _ r s))
            (λ y → subst Q (left y) (q₀ _)) (fst p x))
          (fst eb (λ y → Q (fst j y)) (λ y → prop _) (subst Q (sym (pres1 (snd j))) z)
            (λ v w r s → subst Q (sym (pres· (snd j) v w)) (plus _ _ r s))
            (λ { (z , y) → subst Q (right z y) (q₀ _) }) (fst q x)))

        extend : At.Extend _ U c
        extend T two f = g , read
          where
          module M = AbGroupStr (snd T)
          u = snd ea T two (λ x → f (fzero , x))
          v = snd eb T two (λ { (z , x) → f (fsuc z , x) })
          g = addGroupHom U T (compGroupHom p (fst u)) (compGroupHom q (fst v))
          read : (t : Σ[ z ∈ Fin (suc n) ] I z) → fst g (c t) ≡ f t
          read ((zero , _) , y) = cong (fst g) (left y) ∙ cong₂ M._+_
            (cong (fst (fst u)) (pi (a y)) ∙ snd u y)
            (cong (fst (fst v)) (qi (a y)) ∙ pres1 (snd (fst v))) ∙ M.+IdR _
          read ((suc m , r) , y) = let z = (m , r) in cong (fst g) (right z y) ∙ cong₂ M._+_
            (cong (fst (fst u)) (pj (b (z , y))) ∙ pres1 (snd (fst u)))
            (cong (fst (fst v)) (qj (b (z , y))) ∙ snd v (z , y)) ∙ M.+IdL _

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (retEq; invEq)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
  import HopfInvariantOne.Geometry.ProductCohomologyRange as Prod
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open import AdamsTerms using (H)
  open import SingleEMBasis using (below)
  import FreeBinaryFamily as Basis

  private
    variable n : ℕ

  Product : (Fin n → Pointed₀) → Pointed₀
  Product {n} A = ((i : Fin n) → typ (A i)) , λ i → pt (A i)

  projection : (A : Fin n → Pointed₀) (i : Fin n) → Product A →∙ A i
  projection A i = (λ x → x i) , refl

  module Pair (k : ℕ) (A : Fin (suc k) → Pointed₀) where
    L = A fzero
    tail = λ (i : Fin k) → A (fsuc i)
    R = Product tail
    X = Product A
    Y = Prod.Product∙ L R

    pack : Y →∙ X
    fst pack z (zero , _) = fst z
    fst pack z (suc i , p) = snd z (i , p)
    snd pack = funExt λ { (zero , _) → refl ; (suc i , p) → refl }

    first = projection A fzero
    rest : X →∙ R
    rest = (λ x i → x (fsuc i)) , refl
    unpack : X →∙ Y
    unpack = (λ x → fst first x , fst rest x) , refl
    left = pack ∘∙ Prod.left-inclusion L R
    right = pack ∘∙ Prod.right-inclusion L R

    module At (m d : ℕ) (c : (i : Fin (suc k)) → isConnected (2 + m) (typ (A i)))
      (bound : 2 + d ≤ suc m + suc m) where
      private
        module F = Exact.Functor ℤ/2 d
        module P = Prod.Binary ℤ/2 d L R m m (c fzero)
          (finite-product-connected (2 + m) (λ i → typ (tail i)) (λ i → c (fsuc i))) bound
        both = fst P.equivalence
        pull = λ {B C : Pointed₀} (f : B →∙ C) → coHomHom∙ {G = ℤ/2} d f

        recover : (x : fst (H X d)) →
          coHomFun∙ d unpack (coHomFun∙ d pack x) ≡ x
        recover x = F.compose unpack pack x ∙ F.homotopy (pack ∘∙ unpack) (idfun∙ X)
          (λ z → funExt λ { (zero , _) → refl ; (suc i , p) → refl }) x ∙ F.identity X x

        read : (x : fst (H X d)) → fst both (coHomFun∙ d pack x)
          ≡ (coHomFun∙ d left x , coHomFun∙ d right x)
        read x = funExt⁻ P.equivalence-is-restriction (coHomFun∙ d pack x)
          ∙ λ i → F.compose (Prod.left-inclusion L R) pack x i , F.compose (Prod.right-inclusion L R) pack x i

        detect : (x y : fst (H X d)) → coHomFun∙ d left x ≡ coHomFun∙ d left y →
          coHomFun∙ d right x ≡ coHomFun∙ d right y → x ≡ y
        detect x y u v = sym (recover x) ∙ cong (coHomFun∙ d unpack)
          (sym (retEq both _) ∙ cong (invEq both) (read x ∙ (λ i → u i , v i) ∙ sym (read y))
            ∙ retEq both _) ∙ recover y

      module S = JoinBinaryBases.Split (H L d) (H R d) (H X d)
        (pull first) (pull rest) (pull left) (pull right)
        (λ x → F.compose left first x ∙ F.homotopy (first ∘∙ left) (idfun∙ L) (λ _ → refl) x
             ∙ F.identity L x)
        (λ x → F.compose right rest x ∙ F.homotopy (rest ∘∙ right) (idfun∙ R) (λ _ → refl) x
             ∙ F.identity R x)
        (λ x → F.compose left rest x ∙ F.homotopy (rest ∘∙ left) (const∙ L R) (λ _ → refl) x
             ∙ F.constant L R x)
        (λ x → F.compose right first x ∙ F.homotopy (first ∘∙ right) (const∙ R L) (λ _ → refl) x
             ∙ F.constant R L x)
        detect

  vectors : (d k : ℕ) (A : Fin k → Pointed₀) (I : Fin k → Type)
    (v : (i : Fin k) → I i → fst (H (A i) d)) → (Σ[ i ∈ Fin k ] I i) → fst (H (Product A) d)
  vectors d k A I v (i , t) = coHomFun∙ d (projection A i) (v i t)

  module Range (m d : ℕ) (bound : 2 + d ≤ suc m + suc m) where
    abstract
      free : (k : ℕ) (A : Fin k → Pointed₀) →
        ((i : Fin k) → isConnected (2 + m) (typ (A i))) →
        (I : Fin k → Type) (v : (i : Fin k) → I i → fst (H (A i) d)) →
        ((i : Fin k) → Basis.At.Free (I i) (H (A i) d) (v i)) →
        Basis.At.Free (Σ[ i ∈ Fin k ] I i) (H (Product A) d) (vectors d k A I v)
      free zero A c I v p =
        (λ Q _ z _ _ x → subst Q (isContr→isProp
          (below (Product A) d (finite-product-connected (2 + d) (λ i → typ (A i)) (λ { () }))) _ x) z) ,
        λ W two f → trivGroupHom , λ { (() , _) }
      free (suc k) A c I v p = J.generate , J.extend
        where
        module P = Pair k A
        module F = Exact.Functor ℤ/2 d
        module S = P.At m d c bound
        module J = S.S.Join k I (v fzero)
          (vectors d k P.tail (λ i → I (fsuc i)) (λ i → v (fsuc i)))
          (vectors d (suc k) A I v) (λ x → refl)
          (λ z x → F.homotopy (projection A (fsuc z)) (projection P.tail z ∘∙ P.rest)
              (λ _ → refl) (v (fsuc z) x)
            ∙ sym (F.compose P.rest (projection P.tail z) (v (fsuc z) x)))
          (p fzero) (free k P.tail (λ i → c (fsuc i)) (λ i → I (fsuc i))
            (λ i → v (fsuc i)) (λ i → p (fsuc i)))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false; Bool→Type)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _<ᵇ_; +-assoc; inj-m+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<; <→<ᵗ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected; connected-type-≤)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; EMProduct)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsContraction using (module Family)
open import AdamsTerms using (H; module At)
open import SteenrodShift using (pull; module On)
import SingleEMBasis as Single
import FreeBinaryFamily as Free

private
  pick : {Z : Type} (b : Bool) → (Bool→Type b → Z) → Z → Z
  pick true f x = f _
  pick false f x = x

  hit : {Z : Type} (b : Bool) (f : Bool→Type b → Z) (x : Z)
    (t : Bool→Type b) → pick b f x ≡ f t
  hit true f x t = refl

module Layer (P : Profile) (b : ℕ) where
  Idx = Fin (count P)
  m : Idx → ℕ
  m i = b + shift P (fst i)

  factors : Idx → Pointed₀
  factors i = Single.K (m i)

  coordinates : EMCoordinates
  EMCoordinates.count coordinates = count P
  EMCoordinates.degree coordinates i = suc (m i)
  L = EMProduct coordinates
  at : (i : Idx) → L →∙ factors i
  at = ProductBinaryBasis.projection factors

  fundamental : (i : ℕ) → fst (H L (suc b + shift P i))
  fundamental i = pick (i <ᵇ count P) (λ t → ST.∣ at (i , t) ∣₂) (0ₕ∙ _)
  module C = At.Classes L P b fundamental
  open C public using (strand; expression; term)

  abstract
    reads : (i : Idx) → fundamental (fst i) ≡ ST.∣ at i ∣₂
    reads (i , t) = hit (i <ᵇ count P) (λ p → ST.∣ at (i , p) ∣₂) (0ₕ∙ _) t

    factor-connected : (i : Idx) → isConnected (2 + b) (typ (factors i))
    factor-connected i = connected-type-≤ _ _ (suc-≤-suc (suc-≤-suc ≤SumLeft))
      (isConnectedEM (suc (m i)))

    connected : isConnected (2 + b) (typ L)
    connected = finite-product-connected (2 + b) (λ i → typ (factors i)) factor-connected

  module AtDegree (u : ℕ) where
    d = b + u
    Index : Idx → Type
    Index i = Single.Words (m i) d
    Axis = Σ[ i ∈ Idx ] Index i
    word : (i : Idx) → Index i → fst (H (factors i) (suc d))
    word i = Single.value (m i) d
    axis : Axis → fst (H L (suc d))
    axis = ProductBinaryBasis.vectors (suc d) (count P) factors Index word

    key : Axis → Key
    key (i , w , _) = fst i # w

    well-formed : (t : Axis) → Basic P u (key t)
    well-formed (i , w , a , p) = (<ᵗ→< (snd i) ,
      inj-m+ {m = b} (+-assoc b (shift P (fst i)) (degree w) ∙ p)) , a

    represent : (t : Key) → Basic P u t → Axis
    represent (i # w) ((v , p) , a) = (i , <→<ᵗ v) , w , a ,
      sym (+-assoc b (shift P i) (degree w)) ∙ cong (b +_) p

    abstract
      identify : (t : Axis) → axis t ≡ term u (key t)
      identify t@(i , w , a , p) = sym (At.retract L d _) ∙ cong (fst (At.project L d))
        (W.word (suc (m i)) w low ST.∣ idfun∙ (factors i) ∣₂ (suc d) path ≤-refl (word i (w , a , p))
          (At.evaluate (factors i) d (suc (m i)) w ST.∣ idfun∙ (factors i) ∣₂ path)
          ∙ cong (λ z → At.R.Words.evaluate L w (fst (At.R.embed L (suc (m i))) z))
            (cong ST.∣_∣₂ (∘∙-idʳ (at i)) ∙ sym (reads i)))
        where
        module W = On {0} {suc d} {factors i} {L} (pull (at i) (suc d))
        low : suc (m i) ≤ suc d
        low = suc-≤-suc (subst (m i ≤_) p ≤SumLeft)
        path : HopfInvariantOne.Geometry.ReducedSquaresIntoTotal.output (suc (m i)) w ≡ suc d
        path = Stable.output-degree _ w ∙ cong suc p

    module InRange (bound : 3 + d ≤ suc b + suc b) where
      private
        range : (i : Idx) → d < m i + suc (m i)
        range i = ≤-trans (≤-trans ≤-sucℕ (pred-≤-pred bound))
          (≤-+-≤ {m = b} {n = m i} ≤SumLeft (suc-≤-suc ≤SumLeft))

      abstract
        chart : Free.At.Free Axis (H L (suc d)) axis
        chart = ProductBinaryBasis.Range.free b (suc d) bound (count P) factors factor-connected Index word
          (λ i → Single.free (m i) d (range i))

        generate : Family.Generate (strand u)
        generate Q prop z plus q = fst chart Q prop z plus
          (λ t → subst Q (sym (identify t)) (q (key t) (well-formed t)))

        extend : Family.Extend (strand u)
        extend W two f = let a = snd chart W two (λ t → f (key t))
          in fst a , λ { (i # w) v → cong (fst (fst a)) (sym (identify (represent (i # w) v)))
            ∙ snd a (represent (i # w) v) }
