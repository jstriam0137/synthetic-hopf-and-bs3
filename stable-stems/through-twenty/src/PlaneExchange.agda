{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PlaneExchange where

-- Two adjacent C₄ ⊕ C₂ ⊕ C₂ charts. A suspension p maps the
-- last plane onto the double and the last axis. If an invariant
-- vanishes on p and detects the middle axis, there is a correction
-- of the first generator into ker p. A further suspension q
-- killing the first two axes factors through the remaining bit.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import PlaneExtension using (C₄)
open import SplitKernel using (Klein; e₁; e₂)
open import KleinByKlein using (Model)
open import CyclicPlaneKernel using (line; plane; half)
open IsGroupHom

a = fst line fone
b = fst plane e₁
c = fst plane e₂

module At {G H Y : Group₀} (f : GroupHom Model G) (mono : isInjective f)
  (p : GroupHom Model G) (h : GroupHom G Y)
  (q : GroupHom G H)
  (u : fst f half ≡ fst p c)
  (v : fst f c ≡ fst p b)
  (off : (x : fst Model) → isInKer h (fst p x))
  (live : ¬ isInKer h (fst f b))
  (first : isInKer q (fst f a))
  (second : isInKer q (fst f b)) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    module R = GroupStr (snd Y)
    module M = GroupStr (snd Model)
    r = compGroupHom f h
    s = compGroupHom f q
    abstract
      zero : isInKer r half
      zero = cong (fst h) u ∙ off c
      last : isInKer r c
      last = cong (fst h) v ∙ off b
      mono-f : isMono f
      mono-f = isInjective→isMono f mono

      repair : (x : fst Model) → Period 2 Model x → isInKer r x → fst f x ≡ fst p a →
        Σ[ z ∈ fst Model ] (pos 2 ℤ[ Model ]· z ≡ half) × isInKer p z
      repair ((0 , _) , (0 , _) , (0 , _)) t w e = a , refl , sym e ∙ pres1 (snd f)
      repair ((0 , _) , (0 , _) , (1 , _)) t w e = a M.· b , refl ,
        pres· (snd p) a b ∙ cong₂ A._·_ (sym e) (sym v)
          ∙ sym (pres· (snd f) c c) ∙ pres1 (snd f)
      repair ((0 , _) , (0 , _) , (2 , ())) t w e
      repair ((0 , _) , (1 , _) , (0 , _)) t w e = Empty.rec (live w)
      repair ((0 , _) , (1 , _) , (1 , _)) t w e = Empty.rec (live
        (sym (pres· (snd r) b c ∙ cong (fst r b R.·_) last ∙ R.·IdR _) ∙ w))
      repair ((0 , _) , (1 , _) , (2 , ())) t w e
      repair ((0 , _) , (2 , ()) , k) t w e
      repair ((1 , _) , j , k) t w e = Empty.rec (snotz (cong (λ y → fst (fst y)) t))
      repair ((2 , _) , (0 , _) , (0 , _)) t w e = a M.· c , refl ,
        pres· (snd p) a c ∙ cong₂ A._·_ (sym e) (sym u)
          ∙ sym (pres· (snd f) half half) ∙ pres1 (snd f)
      repair ((2 , _) , (0 , _) , (1 , _)) t w e = a M.· (c M.· b) , refl ,
        pres· (snd p) a (c M.· b) ∙ cong₂ A._·_ (sym e)
          (pres· (snd p) c b ∙ cong₂ A._·_ (sym u) (sym v) ∙ sym (pres· (snd f) half c))
          ∙ sym (pres· (snd f) (half M.· c) (half M.· c)) ∙ pres1 (snd f)
      repair ((2 , _) , (0 , _) , (2 , ())) t w e
      repair ((2 , _) , (1 , _) , (0 , _)) t w e = Empty.rec (live
        (sym (pres· (snd r) half b ∙ cong (R._· fst r b) zero ∙ R.·IdL _) ∙ w))
      repair ((2 , _) , (1 , _) , (1 , _)) t w e = Empty.rec (live
        (sym (pres· (snd r) (half M.· c) b ∙ cong (R._· fst r b)
          (pres· (snd r) half c ∙ cong₂ R._·_ zero last ∙ R.·IdL _) ∙ R.·IdL _) ∙ w))
      repair ((2 , _) , (1 , _) , (2 , ())) t w e
      repair ((2 , _) , (2 , ()) , k) t w e
      repair ((3 , _) , j , k) t w e = Empty.rec (snotz (cong (λ y → fst (fst y)) t))
      repair ((4 , ()) , j , k) t w e

  abstract
    correction : Period 2 G (fst p a) → isInIm f (fst p a) →
      T.∥ Σ[ z ∈ fst Model ] (pos 2 ℤ[ Model ]· z ≡ half) × isInKer p z ∥₁
    correction t = T.map (λ { (x , e) → repair x
      (mono-f {pos 2 ℤ[ Model ]· x} {M.1g}
        (homPresℤ· f x (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) e ∙ t ∙ sym (pres1 (snd f))))
      (cong (fst h) e ∙ off a) e })

    killed : isInKer q (fst p c)
    killed = cong (fst q) (sym u) ∙ homPresℤ· s a (pos 2)
      ∙ cong (pos 2 ℤ[ H ]·_) first ∙ rUnitℤ· H (pos 2)

  private
    abstract
      off-a : (i : fst C₄) → isInKer s (fst line i)
      off-a (0 , _) = pres1 (snd s)
      off-a (1 , _) = first
      off-a (2 , _) = cong (fst q) u ∙ killed
      off-a (3 , _) = pres· (snd s) a half ∙ cong₂ B._·_ first (cong (fst q) u ∙ killed) ∙ B.·IdR _
      off-a (4 , ())

      off-b : (x : fst Klein) → isInKer s (fst plane x) ⊎ (fst s (fst plane x) ≡ fst q (fst p b))
      off-b ((0 , _) , (0 , _)) = inl (pres1 (snd s))
      off-b ((0 , _) , (1 , _)) = inr (cong (fst q) v)
      off-b ((0 , _) , (2 , ()))
      off-b ((1 , _) , (0 , _)) = inl second
      off-b ((1 , _) , (1 , _)) = inr
        (pres· (snd s) b c ∙ cong (B._· fst s c) second ∙ B.·IdL _ ∙ cong (fst q) v)
      off-b ((1 , _) , (2 , ()))
      off-b ((2 , ()) , k)
  abstract
    cases : (x : fst Model) → isInKer s x ⊎ (fst s x ≡ fst q (fst p b))
    cases (i , t) = Sum.map (step ∙_) (step ∙_) (off-b t)
      where
      step : fst s (i , t) ≡ fst s (fst plane t)
      step = cong (fst s) (sym (≡-× (GroupStr.·IdR (snd C₄) i) (GroupStr.·IdL (snd Klein) t)))
        ∙ pres· (snd s) (fst line i) (fst plane t) ∙ cong (B._· fst s (fst plane t)) (off-a i)
        ∙ B.·IdL _

-- In the preceding exact sequence, d kills the plane. The
-- correction proves it has an element of order four in its
-- image, forcing equality with that plane in the kernel.
module Boundary {G W : Group₀} (p : GroupHom Model G)
  (d i : GroupHom Model W) (mono : isInjective i)
  (off : (v : fst Klein) → isInKer d (fst plane v))
  (before : (x : fst Model) → isInKer p x → isInIm d (fst i x))
  (fix : T.∥ Σ[ z ∈ fst Model ] (pos 2 ℤ[ Model ]· z ≡ half) × isInKer p z ∥₁) where
  private
    module A = GroupStr (snd W)
    module M = GroupStr (snd Model)
    module C = GroupStr (snd C₄)
    module K = GroupStr (snd Klein)
    h = compGroupHom line d
    abstract
      value : (x : fst Model) → fst d x ≡ fst h (fst x)
      value (v , t) = cong (fst d) (sym (≡-× (C.·IdR v) (K.·IdL t)))
        ∙ pres· (snd d) (fst line v) (fst plane t) ∙ cong (fst h v A.·_) (off t) ∙ A.·IdR _

      two : isInKer d half → (v : fst C₄) → Period 2 W (fst h v)
      two w (0 , _) = sym (homPresℤ· h fzero (pos 2)) ∙ pres1 (snd h)
      two w (1 , _) = sym (homPresℤ· h fone (pos 2)) ∙ w
      two w (2 , _) = sym (homPresℤ· h (2 , tt) (pos 2)) ∙ pres1 (snd h)
      two w (3 , _) = sym (homPresℤ· h (3 , tt) (pos 2)) ∙ w
      two w (4 , ())

      live : ¬ isInKer d half
      live w = T.rec Empty.isProp⊥ (λ { (z , t , r) → T.rec Empty.isProp⊥ (λ { (x , e) →
        snotz (cong (λ u → fst (fst u)) (mono half (cong (fst i) (sym t)
          ∙ homPresℤ· i z (pos 2) ∙ cong (pos 2 ℤ[ W ]·_) (sym e ∙ value x) ∙ two w (fst x)))) })
        (before z r) }) fix

      detect : isInjective h
      detect (0 , _) t = refl
      detect (1 , _) t = Empty.rec (live (homPresℤ· h fone (pos 2)
        ∙ cong (pos 2 ℤ[ W ]·_) t ∙ rUnitℤ· W (pos 2)))
      detect (2 , _) t = Empty.rec (live t)
      detect (3 , _) t = Empty.rec (live (homPresℤ· h (3 , tt) (pos 2)
        ∙ cong (pos 2 ℤ[ W ]·_) t ∙ rUnitℤ· W (pos 2)))
      detect (4 , ()) t

  abstract
    plane-only : (x : fst Model) → isInKer d x → x ≡ fst plane (snd x)
    plane-only x t = ≡-× (detect (fst x) (sym (value x) ∙ t)) refl
