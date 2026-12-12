{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import HopfKernel.Brunerie using (module Critical)

private
  module OddSquare where
    open import Cubical.Foundations.GroupoidLaws using (symDistr; cong-∙; rCancel; rUnit)
    open import Cubical.Data.Nat using (isSetℕ; +-comm)
    open import Cubical.HITs.Sn
    open import Cubical.HITs.Sn.Multiplication
    open import Cubical.HITs.Join
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
    open import Cubical.Homotopy.Connected using (isConnectedPathP; isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (-Π)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

    w5 : S₊ 9 → S₊ 5
    w5 = fst (Critical.w 3)

    private
      J₄ = join (S₊ 4) (S₊ 4)
      to = join→Sphere 4 4
      from = sphere→Join 4 4
      pre : J₄ → S₊ 5
      pre = fst ([_∣_]-pre {n = 4} {m = 4} (idfun∙ (S₊∙ 5)) (idfun∙ (S₊∙ 5)))

      -- Reverse the join and reflect each factor.
      flip : J₄ → J₄
      flip (inl a) = inr (invSphere a)
      flip (inr b) = inl (invSphere b)
      flip (push a b i) = push (invSphere b) (invSphere a) (~ i)

      abstract
        loops : (a b : S₊ 4)
          → sym ((σS (invSphere a) ∙ refl) ∙ (σS (invSphere b) ∙ refl))
            ≡ (σS b ∙ refl) ∙ (σS a ∙ refl)
        loops a b = symDistr _ _ ∙ cong₂ _∙_ (back b) (back a)
          where
          back : (a : S₊ 4) → sym (σS (invSphere a) ∙ refl) ≡ (σS a ∙ refl)
          back a = cong sym (sym (rUnit _) ∙ σ-invSphere 3 a) ∙ rUnit (σS a)

        fixes : (x : J₄) → pre (flip x) ≡ pre x
        fixes (inl a) = refl
        fixes (inr b) = refl
        fixes (push a b i) j = loops a b j i

        -- Commuting the two factors has sign (-1)^(4·4) = 1.
        untwist : (a b : S₊ 4) → (invSphere b ⌣S invSphere a) ≡ a ⌣S b
        untwist a b = ⌣Sinvₗ b (invSphere a)
          ∙ cong invSphere (⌣Sinvᵣ b a) ∙ invSphere² 8 (b ⌣S a)
          ∙ comm⌣S b a
          ∙ cong (λ p → subst S₊ p (-S^ 16 (a ⌣S b))) (isSetℕ 8 8 (+-comm 4 4) refl)
          ∙ transportRefl _ ∙ -S^·2 8 (a ⌣S b)

        reverse : (u : S₊ 8) → sym (σS u) ≡ cong invSphere' (σS u)
        reverse u = rUnit _ ∙ cong (sym (σS u) ∙_) (sym (rCancel (merid (ptSn 8))))
          ∙ sym (cong-∙ invSphere' (merid u) (sym (merid (ptSn 8))))

        reflects : (x : J₄) → to (flip x) ≡ invSphere' (to x)
        reflects (inl a) = refl
        reflects (inr b) = refl
        reflects (push a b i) j =
          (cong (λ u → sym (σS u)) (untwist a b) ∙ reverse (a ⌣S b)) j i

        from-reflect : (x : S₊ 9) → from (invSphere' x) ≡ flip (from x)
        from-reflect x = cong from
          (cong invSphere' (sym (Iso.sec (IsoSphereJoin 4 4) x)) ∙ sym (reflects (from x)))
          ∙ Iso.ret (IsoSphereJoin 4 4) (flip (from x))

    abstract
      invariant : w5 ∘ invSphere' ≡ w5
      invariant = funExt λ x → cong pre (from-reflect x) ∙ fixes (from x)

    private
      module W = Critical 3
      module U = GroupStr (snd W.G)
      abstract
        negative : fst (-Π W.w) ≡ w5
        negative = funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) ∙ invariant

        self-inverse : U.inv W.square ≡ W.square
        self-inverse = PT.rec (U.is-set _ _) (λ p → cong ST.∣_∣₂ (ΣPathP (negative , p)))
          (Iso.inv propTruncTrunc1Iso (fst (isConnectedSubtr 1 3
            (isConnectedPathP 4 {A = λ i → negative i (ptSn 9) ≡ ptSn 5}
              (isConnectedPathSⁿ 4 (w5 (ptSn 9)) (ptSn 5)) (snd (-Π W.w)) (snd W.w)))))

    abstract
      twice : pos 2 ℤ[ W.G ]· W.square ≡ U.1g
      twice = cong (W.square U.·_) (U.·IdR W.square ∙ sym self-inverse) ∙ U.·InvR W.square

-- This argument is independent of both Hopf fibrations.  The two
-- kernels are controlled by different columns of the James sequences.
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; toSusp)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as J

module Step (r n : ℕ) where
  open B.Reduction r n
  open J.Step r n using (S; V)
  module U = GroupStr (snd S)
  private
    rim = π'∘∙Hom (suc n) M.rim
    inc = M.Q.fib→A (suc n)
    adj = fst R.adj
    toLoop = π'∘∙Hom (suc n) M.read
  column = compGroupHom rim inc

  abstract
    trace : suc (suc n) + 2 ≤ 3 · M.d → suc (suc n) + 1 ≤ M.t
      → (x : fst S) → isInKer suspension x → isInIm column x
    trace read-conn rim-conn x p = PT.rec PT.squash₁
      (λ { (v , e) → PT.map (λ { (y , q) → y , cong (fst inc) q ∙ e })
        (post-surjective (suc n) M.rim (isConnectedFun≤ _ _ _ rim-conn M.rim-connected) v) })
      (M.Q.Ker-A→B⊂Im-fib→A (suc n) x
        (post-injective (suc n) M.read (isConnectedFun≤ _ _ _ read-conn M.read-connected)
          (fst bottom x) (sym (Iso.ret adj _) ∙ cong (Iso.inv adj)
            (R.realize-bottom x ∙ p ∙ sym (IsGroupHom.pres1 (snd R.realize)))
            ∙ Iso.ret adj _ ∙ IsGroupHom.pres1 (snd toLoop))))

    exponent : suc (suc n) + 2 ≤ 3 · M.d → suc (suc n) + 1 ≤ M.t
      → ((y : π' (suc (suc n)) (S₊∙ M.s)) → pos 2 ℤ[ S ]· fst column y ≡ U.1g)
      → (x : fst S) → isInKer suspension x → pos 2 ℤ[ S ]· x ≡ U.1g
    exponent read-conn rim-conn kill x p = PT.rec (U.is-set _ _)
      (λ { (y , e) → cong (pos 2 ℤ[ S ]·_) (sym e) ∙ kill y })
      (trace read-conn rim-conn x p)

module Five = Step 3 10
module Six = Step 4 11
Source = J.UpFive.S
module U = GroupStr (snd Source)

private
  module W = Critical 3
  module M = B.Five.M
  forget : M.Q.fib →∙ M.X
  forget = fst , refl
  attaching = [_∣_]-pre {n = 4} {m = 4} (idfun∙ M.X) (idfun∙ M.X)

  -- Same comparison as the critical suspension kernel, now used one
  -- degree above the integral column.
  fold-to-pre : (x : join (S₊ 4) (S₊ 4))
    → fold⋁ (M.J₂.W x) ≡ fst attaching x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ M.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  abstract
    compare : forget ∘∙ M.rim ≡ W.w
    compare = ΣPathP (funExt (λ a → fold-to-pre (sphere→Join 4 4 a)) , refl)

  module Pre (β : S₊∙ 11 →∙ S₊∙ 8) where
    pre : (S₊∙ 9 →∙ S₊∙ 5) → S₊∙ 12 →∙ S₊∙ 5
    pre f = (λ x → fst f (suspFun (fst β) x)) , snd f

    loop-naturality : (x : S₊ 11) → cong (suspFun (fst β)) (toSusp (S₊∙ 11) x)
                          ≡ toSusp (S₊∙ 8) (fst β x)
    loop-naturality x = cong-∙ (suspFun (fst β)) (merid x) (sym (merid (pt (S₊∙ 11))))
              ∙ cong (λ z → merid (fst β x) ∙ sym (merid z)) (snd β)

    loop-part : (f : S₊∙ 9 →∙ S₊∙ 5) (x : S₊ 11) →
      (sym (snd f) ∙∙ cong (fst f) (toSusp (S₊∙ 8) (fst β x)) ∙∙ snd f)
      ≡ (sym (snd f) ∙∙ cong (fst (pre f)) (toSusp (S₊∙ 11) x) ∙∙ snd f)
    loop-part f x = cong (λ p → sym (snd f) ∙∙ cong (fst f) p ∙∙ snd f) (sym (loop-naturality x))

    pre-product : (f g : S₊∙ 9 →∙ S₊∙ 5) → pre (∙Π f g) ≡ ∙Π (pre f) (pre g)
    pre-product f g k .fst north = pt (S₊∙ 5)
    pre-product f g k .fst south = pt (S₊∙ 5)
    pre-product f g k .fst (merid x i) = cong₂ _∙_ (loop-part f x) (loop-part g x) k i
    pre-product f g k .snd = refl

    normalized : (f : S₊∙ 9 →∙ S₊∙ 5) → pre f ≡ f ∘∙ suspMap 10 β
    normalized f k .fst north = fst f north
    normalized f k .fst south = fst f (merid (pt (S₊∙ 8)) (~ k))
    normalized f k .fst (merid a i) = fst f
      (compPath-filler (merid (fst β a)) (sym (merid (pt (S₊∙ 8)))) k i)
    normalized f k .snd = lUnit (snd f) k

    induced : GroupHom W.G Source
    induced = ST.map pre , makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      λ f g → cong ST.∣_∣₂ (pre-product f g))

    match : fst Five.column ST.∣ suspMap 10 β ∣₂ ≡ fst induced W.square
    match = cong ST.∣_∣₂ (sym (∘∙-assoc forget M.rim (suspMap 10 β))
      ∙ cong (_∘∙ suspMap 10 β) compare ∙ sym (normalized W.w))

    kill : pos 2 ℤ[ Source ]· fst Five.column ST.∣ suspMap 10 β ∣₂ ≡ U.1g
    kill = cong (pos 2 ℤ[ Source ]·_) match ∙ sym (homPresℤ· induced W.square (pos 2))
      ∙ cong (fst induced) OddSquare.twice ∙ IsGroupHom.pres1 (snd induced)

  abstract
    first : (y : π' 12 (S₊∙ 9)) → pos 2 ℤ[ Source ]· fst Five.column y ≡ U.1g
    first = ST.elim (λ _ → ST.isSetPathImplicit) λ f → PT.rec (U.is-set _ _)
      (λ { (β , p) → cong (λ g → pos 2 ℤ[ Source ]· fst Five.column ST.∣ g ∣₂) (sym p) ∙ Pre.kill β })
      (isConnectedSuc→isSurjection {n = 4} (isConnectedSuspMap 10 7) f)

  raise-eta-square : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
      → Bound 2 (π' (5 + k) (S₊∙ (3 + k)))
      → Bound 2 (π' (6 + k) (S₊∙ (4 + k)))
  raise-eta-square k conn = group-surjection-bound
    (suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + k))
    (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
      PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (4 + k) (2 + k))) f))

  A = π'Gr 12 (S₊∙ 11)
  module V = GroupStr (snd A)
  module T = GroupStr (snd J.UpSix.S)
  abstract
    second : (y : fst A) → pos 2 ℤ[ J.UpSix.S ]· fst Six.column y ≡ T.1g
    second y = sym (homPresℤ· Six.column y (pos 2)) ∙ cong (fst Six.column)
      (cong (y V.·_) (V.·IdR y) ∙ J.Tiny.square A
        (raise-eta-square 7 (7 , refl) (raise-eta-square 6 (6 , refl) B.eleven-nine)) y)
      ∙ IsGroupHom.pres1 (snd Six.column)

abstract
  at-five : (x : fst Source) → isInKer B.Five.suspension x → pos 2 ℤ[ Source ]· x ≡ U.1g
  at-five = Five.exponent (1 , refl) (0 , refl) first

  at-six : (x : fst J.UpSix.S) → isInKer B.Six.suspension x → pos 2 ℤ[ J.UpSix.S ]· x ≡ T.1g
  at-six = Six.exponent (3 , refl) (2 , refl) second

  kernel : (x : fst Source) → isInKer J.double x → pos 4 ℤ[ Source ]· x ≡ U.1g
  kernel x p = multiply Source x 2 2 ∙ at-five (pos 2 ℤ[ Source ]· x)
    (homPresℤ· B.Five.suspension x (pos 2) ∙ at-six _ p)
